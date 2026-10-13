/*   Type:        ANTLR
 *   Title:       LCTRS grammar of the ARI format
 *   Description: A grammar for logically constrained TRSs in the ARI format,
 *                see https://project-coco.uibk.ac.at/ARI/lctrs.php
 *   Project:     AProVE
 *   Department:  RWTH Aachen / Templergraben 55 / D-52056 Aachen
 *
 *      LCTRS ::= ( format LCTRS (:smtlib standard)? )
 *                    theory+ smt-def* sort-decl* fun-decl* entrypoint? rule*
 *     theory ::= ( theory smt-theory )
 *  sort-decl ::= ( sort identifier )
 *       sort ::= identifier | ( _ identifier+ )
 *    smt-def ::= ( define-fun identifier ( vars ) sort formula )
 *   fun-decl ::= ( fun identifier type )
 *       type ::= sort | ( -> sort+ sort )
 *       rule ::= ( rule term term (:guard term)? (:var ( vars ))? )
 *       vars ::= (( identifier sort ))*
 *
 *   In addition, the declaration ( entrypoint identifier ) of the integer transition systems of the TPDB
 *   is accepted. The parser accepts the declarations in any order, and the builder reports those out of
 *   this order. The parser passes every declaration on to aprove.input.Programs.ariLctrs.LctrsBuilder,
 *   with the terms as written (aprove.input.Programs.ariLctrs.RawTerm); the builder collects the
 *   declarations, and aprove.input.Programs.ariLctrs.LctrsResolver resolves the identifiers of the terms
 *   (a symbol must be declared before it is used) and infers and checks their sorts.
 */

grammar ariLctrs;

options {
    language = Java;
}

@lexer::header {
package aprove.input.Generated.ariLctrs;
}

@lexer::members {
    /** The errors of the lexer, which would otherwise only be printed. */
    private final java.util.List<RecognitionException> lexerErrors = new java.util.ArrayList<RecognitionException>();

    public java.util.List<RecognitionException> getLexerErrors() {
        return this.lexerErrors;
    }

    @Override
    public void reportError(RecognitionException e) {
        this.lexerErrors.add(e);
    }
}

@header {
package aprove.input.Generated.ariLctrs;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

import aprove.input.Programs.ariLctrs.LctrsBuilder;
import aprove.input.Programs.ariLctrs.RawTerm;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.dpframework.LCTRSProblem.LCTRSSort;
}

@members {
    /** The number of parentheses of terms that are open at the current position. */
    private int depth = 0;

    /** Skips the term at the current position, which starts with a parenthesis, without recursion. */
    private void skipTerm() {
        int open = 0;
        do {
            final int la = input.LA(1);
            if (la == EOF) {
                return;
            }
            open += la == LPAR ? 1 : la == RPAR ? -1 : 0;
            input.consume();
        } while (open > 0);
    }

    // reject unsupported inputs instead of recovering by deleting or inserting a token
    @Override
    protected Object recoverFromMismatchedToken(IntStream input, int ttype, org.antlr.runtime.BitSet follow)
        throws RecognitionException
    {
        throw new MismatchedTokenException(ttype, input);
    }
}

// ... and instead of recovering using the follow set (as in ariTrs.g)
@rulecatch {
catch (RecognitionException e) {
    if (true) {
        // if (true): kludge to persuade the Java compiler that some later
        // (here auto-generated) unreachable return statements might be
        // reachable after all and is thus not to be deemed a compile error
        throw e;
    }
}
}

lctrs[LctrsBuilder b]
    : LPAR k=FORMAT fmt=identifier[$b] ( SMTLIB std=identifier[$b] )? RPAR { $b.format($fmt.s, $std.s, $k.line); }
      ( LPAR decl[$b] RPAR )*
      EOF
;

decl[LctrsBuilder b]
    @init {
        RawTerm guard = null;
        boolean hasGuard = false;
    }
    : k=THEORY id=identifier[$b] { $b.theory($id.s, $k.line); }
    | k=SORT id=identifier[$b] { $b.declareSort($id.s, $k.line); }
    | k=DEFINE_FUN id=identifier[$b] LPAR ps=vars[$b] RPAR s=sort[$b] body=term[$b] {
        $b.define($id.s, $ps.map, $s.rs, $body.t, $k.line);
      }
    | k=FUN id=identifier[$b] ty=type[$b] { $b.function($id.s, $ty.sorts, $k.line); }
    | k=RULE l=term[$b] r=term[$b] ( GUARD g=term[$b] { guard = $g.t; hasGuard = true; } )?
      ( VAR LPAR vs=vars[$b] RPAR )? {
        $b.rule($l.t, $r.t, hasGuard, guard, $vs.map, $k.line);
      }
    | k=ENTRYPOINT id=identifier[$b] { $b.entrypoint($id.s, $k.line); }
;

sort[LctrsBuilder b] returns [LCTRSSort rs]
    @init {
        List<String> names = new ArrayList<String>();
        boolean indexed = false;
        int line = input.LT(1).getLine();
    }
    @after {
        $rs = $b.sort(names, indexed, line);
    }
    : id=identifier[$b] { names.add($id.s); }
    | LPAR UNDERSCORE ( i=identifier[$b] { names.add($i.s); } )+ RPAR { indexed = true; }
;

/* the sorts of the arguments followed by the sort of the result */
type[LctrsBuilder b] returns [List<LCTRSSort> sorts]
    @init {
        $sorts = new ArrayList<LCTRSSort>();
    }
    : s=sort[$b] { $sorts.add($s.rs); }
    | LPAR ARROW a=sort[$b] { $sorts.add($a.rs); } ( r=sort[$b] { $sorts.add($r.rs); } )+ RPAR
;

vars[LctrsBuilder b] returns [Map<TRSVariable, LCTRSSort> map]
    @init {
        $map = new LinkedHashMap<TRSVariable, LCTRSSort>();
    }
    : ( p=LPAR id=identifier[$b] s=sort[$b] RPAR { $b.variable($map, $id.s, $s.rs, $p.line); } )*
;

/*
 * null if the term contains something that is not supported (reported by the builder). Terms nested more
 * deeply than RawTerm.MAX_NESTING_DEPTH are skipped and reported, so that the recursion of the parser
 * and of the later passes cannot exhaust the stack.
 */
term[LctrsBuilder b] returns [RawTerm t]
    @init {
        List<RawTerm> args = new ArrayList<RawTerm>();
        int line = input.LT(1).getLine();
        int column = input.LT(1).getCharPositionInLine();
        boolean nested = input.LA(1) == LPAR;
        if (nested && this.depth == RawTerm.MAX_NESTING_DEPTH) {
            this.skipTerm();
            return $b.tooDeep(line, column);
        }
        if (nested) {
            this.depth++;
        }
    }
    @after {
        if (nested) {
            this.depth--;
        }
    }
    : id=identifier[$b] { $t = new RawTerm($id.s, args, line, column); }
    | LPAR
      ( q=(FORALL | EXISTS) LPAR vars[$b] RPAR term[$b] { $t = $b.quantifier($q.text, line, column); }
      | h=head[$b] ( a=term[$b] { args.add($a.t); } )+ {
          $t = args.contains(null) ? null : new RawTerm($h.s, args, line, column);
        }
      )
      RPAR
;

/* the symbol at the root of an application: an identifier or an indexed identifier like (_ divisible 2) */
head[LctrsBuilder b] returns [String s]
    @init {
        StringBuilder indexed = new StringBuilder("(_");
    }
    : id=identifier[$b] { $s = $id.s; }
    | LPAR UNDERSCORE ( i=identifier[$b] { indexed.append(' ').append($i.s); } )+ RPAR {
        $s = indexed.append(')').toString();
      }
;

/* the words of the declarations are no reserved words of SMT-LIB and can be used as identifiers */
identifier[LctrsBuilder b] returns [String s]
    : tok=(SYMBOL | FORMAT | THEORY | SORT | DEFINE_FUN | FUN | RULE | ENTRYPOINT | ARROW) { $s = $tok.text; }
    | q=QUOTED_SYMBOL { $s = $b.quoted($q.text, $q.line); }
;

LPAR                : '(';
RPAR                : ')';
FORMAT              : 'format';
THEORY              : 'theory';
SORT                : 'sort';
DEFINE_FUN          : 'define-fun';
FUN                 : 'fun';
RULE                : 'rule';
ENTRYPOINT          : 'entrypoint';
ARROW               : '->';
UNDERSCORE          : '_';
FORALL              : 'forall';
EXISTS              : 'exists';
SMTLIB              : ':smtlib';
GUARD               : ':guard';
VAR                 : ':var';

/* simple symbols of SMT-LIB and the literals, e.g. numerals */
SYMBOL
    : SYMBOL_CHAR+
;

fragment SYMBOL_CHAR
    : 'a'..'z' | 'A'..'Z' | '0'..'9'
    | '~' | '!' | '@' | '$' | '%' | '^' | '&' | '*' | '_' | '-' | '+' | '=' | '<' | '>' | '.' | '?' | '/' | '#'
    | '\''
;

QUOTED_SYMBOL
    : '|' ~('|' | '\\')* '|'
;

WHITESPACE : ( '\t' | ' ' | '\r' | '\n' )+ { skip(); };

COMMENT : ';' ~( '\r' | '\n' )* { skip(); };
