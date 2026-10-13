package aprove.input.Programs.ariLctrs;

import java.util.*;

import aprove.input.Utility.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.dpframework.LCTRSProblem.*;
import aprove.verification.oldframework.BasicStructures.*;

/**
 * The declarations of an LCTRS read so far and the errors found so far. {@link LctrsBuilder} adds the
 * declarations in the order of the input, and {@link LctrsResolver} resolves the identifiers of the terms by
 * them.
 */
final class LctrsDeclarations {

    /**
     * A definition <code>(define-fun name (parameters) sort body)</code>, whose body uses no other
     * definitions (they are expanded already).
     */
    record Definition(List<TRSVariable> parameters, LCTRSSortDeclaration declaration, TRSTerm body) {
    }

    /** The reserved words of SMT-LIB 2.6 that cannot be used as names (besides values and theory symbols). */
    private static final Set<String> RESERVED = Set.of("as", "let", "forall", "exists", "match", "!", "_");

    private final List<ParseError> errors = new ArrayList<>();

    private LCTRSBackgroundTheory theories = LCTRSBackgroundTheory.of(List.of());

    /** The uninterpreted sorts. */
    private final Set<LCTRSSort> sorts = new LinkedHashSet<>();

    /** The term symbols with their sorts. */
    private final Map<FunctionSymbol, LCTRSSortDeclaration> functions = new LinkedHashMap<>();

    /** The arities of the term symbols and the defined symbols by their names. */
    private final Map<String, Integer> arities = new LinkedHashMap<>();

    /** The definitions by their symbols. */
    private final Map<FunctionSymbol, Definition> definitions = new LinkedHashMap<>();

    /** The operations with an index that occur in the terms. */
    private final Map<FunctionSymbol, LCTRSTheoryOp> indexedOps = new LinkedHashMap<>();

    List<ParseError> errors() {
        return this.errors;
    }

    /**
     * @param column the column, or -1 if the error concerns the whole declaration
     * @return the error, which is added to the errors
     */
    ParseError error(final int line, final int column, final String message) {
        final ParseError pe = new ParseError(ParseError.ERROR);
        pe.setLine(line);
        if (column >= 0) {
            pe.setColumn(column);
        }
        pe.setMessage(message);
        this.errors.add(pe);
        return pe;
    }

    LCTRSBackgroundTheory theories() {
        return this.theories;
    }

    void setTheories(final LCTRSBackgroundTheory theories) {
        this.theories = theories;
    }

    /**
     * @return false if the sort is declared already
     */
    boolean addSort(final LCTRSSort sort) {
        return this.sorts.add(sort);
    }

    /**
     * @return true iff the sort is declared or a sort of the theories
     */
    boolean hasSort(final LCTRSSort sort) {
        return this.sorts.contains(sort) || this.theories.hasSort(sort);
    }

    void addFunction(final String name, final LCTRSSortDeclaration declaration) {
        this.arities.put(name, declaration.arity());
        this.functions.put(FunctionSymbol.create(name, declaration.arity()), declaration);
    }

    void addDefinition(final String name, final Definition definition) {
        this.arities.put(name, definition.parameters().size());
        this.definitions.put(FunctionSymbol.create(name, definition.parameters().size()), definition);
    }

    Map<FunctionSymbol, LCTRSSortDeclaration> functions() {
        return this.functions;
    }

    /**
     * @return the arity of the term symbol or defined symbol with this name, or null if there is none
     */
    Integer arity(final String name) {
        return this.arities.get(name);
    }

    /**
     * @return the definition of f, or null if f is no defined symbol
     */
    Definition definition(final FunctionSymbol f) {
        return this.definitions.get(f);
    }

    void registerIndexedOp(final LCTRSTheoryOp op) {
        this.indexedOps.put(op.symbol(), op);
    }

    /**
     * @return true iff the name is used by the theories: as literal, as theory symbol, as the name of the
     * function symbol of an operation (like <code>=@Int</code>) or as reserved word
     */
    boolean isTheoryName(final String name) {
        return LctrsDeclarations.RESERVED.contains(name) || LCTRSValue.parse(name) != null
            || RawTerm.isNumberLiteral(name) || this.theories.isOperationName(name);
    }

    LCTRSSignature signature() {
        return new LCTRSSignature(this.theories, this.sorts, this.functions, this.indexedOps);
    }

}
