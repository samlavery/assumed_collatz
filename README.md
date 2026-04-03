# AssumedCollatz

Lean 4 formalization of a conditional proof strategy for the odd Collatz conjecture.

The primary theorem stack is:

`LowValuationDensityInputDiv + no nontrivial cycles -> collatz_conjecture_meaningful`

and the primary predictor-facing bridge target is:

`PredictorContext -> EventualCriticalResidueSqrtInputDiv`

meaning: if the analytic predictor package yields tail `sqrt`-scale discrepancy
control on the three critical residue counts for divergent odd orbits, and
nontrivial odd cycles are excluded, the formal proof in this repo derives odd
Collatz termination. The stronger bounded-error and pole bridges remain
available as parallel interfaces.

The closest direct bridge into the existing no-divergence proof is:

`PredictorContext -> CriticalResidueDensityCenteredInputDiv`

which packages control of the centered density generating remainder and implies
the divergent-restricted pole input directly.

The single advertised hard theorem is now the exceptional-set form of that
same bridge:

`PredictorContext -> ∀ n ≥ 3 odd divergent, ¬ CenteredExceptionalOrbitSet n`

where `CenteredExceptionalOrbitSet` is defined in
`AssumedCollatz/MagicPredictorBridge.lean` by failure of centered Abel
negligibility on a divergent orbit. A finer low-modulus Fourier exceptional-set
layer remains in the bridge file as a structured subproblem.

## Proof Structure

The main path through the repo is:

`PredictorContext`
`-> PredictorEliminatesCenteredExceptionalOrbitSet`
`-> CriticalResidueDensityCenteredInputDiv`
`-> CriticalResidueDensityPoleInputDiv`
`-> CriticalResidueDensityAbelInputDiv`
`-> no divergent odd orbits`
`-> collatz_conjecture_meaningful`

The proof works as follows:

- `CenteredExceptionalOrbitSet` isolates the only bad case needed for divergence:
  a divergent odd orbit whose centered critical density generating function is
  not Abel-negligible.
- Eliminating that exceptional set gives `CriticalResidueDensityCenteredInputDiv`
  directly.
- The centered input implies the pole input by the identity
  `criticalResidueDensityGenerating = principalPart + centeredRemainder`.
- The pole input implies the Abel limit `criticalResidueDensityAbelMean -> 7/8`.
- Since `7/8 > 3/4`, some finite orbit prefix has critical density above the
  descent threshold, which forces an actual descent and contradicts divergence.

There are stronger appendix-style bridge routes in the repo:

- character cancellation
- `sqrt` discrepancy
- bounded discrepancy
- low-modulus Fourier cancellation

but the centered exceptional-set route is the smallest public bottleneck.

## Axiom Surface

There are three top-level assumptions in the current development:

1. `PrimeBalanceHypothesis` in `AssumedCollatz/MagicPredictorBridge.lean`
   is defined to be `RiemannHypothesis`.
2. `MagicPredictor` in `AssumedCollatz/MagicPredictorBridge.lean`
   is the semantic GRH-style statement that every zero of
   `DirichletCharacter.LFunction` in the open strip has real part `1/2`.
3. `no_zeros_implies_bias_decay` in `AssumedCollatz/BiasToZero.lean`
   is the one explicit Lean `axiom`. It represents the standard explicit-formula
   theorem that if a non-principal Dirichlet `L`-function has no zeros in the
   critical strip, then the associated logarithmic twisted-von-Mangoldt bias
   decays.

The first two are not Lean `axiom` declarations; they are proposition-valued
definitions that package the intended RH/GRH assumptions semantically. The
third is an explicit external theorem placeholder, used because Mathlib does
not currently formalize the full Perron / contour-shift / explicit-formula
machinery needed for that result.

## Completeness Status

- There are no `sorry` or `admit` placeholders in the main repo.
- The only explicit `axiom` declaration in the codebase is
  `no_zeros_implies_bias_decay` in `AssumedCollatz/BiasToZero.lean`.
- The remaining mathematical bottleneck is not a hidden proof hole; it is the
  stated theorem
  `PredictorContext -> ∀ n ≥ 3 odd divergent, ¬ CenteredExceptionalOrbitSet`.

## What This Repo Proves

- `collatz_conjecture_meaningful` in `AssumedCollatz/CollatzConditional.lean`:
  every odd positive integer reaches `1`, assuming divergent-orbit valuation
  density input and the absence of nontrivial odd cycles.
- `collatz_conjecture_meaningful_of_predictor_sqrtDiv`
  in `AssumedCollatz/CollatzConditional.lean`:
  the predictor-facing meaningful theorem using the divergent-restricted
  `sqrt` discrepancy bridge.
- `collatz_conjecture_meaningful_of_predictor_boundedErrorDiv`
  in `AssumedCollatz/CollatzConditional.lean`:
  the predictor-facing meaningful theorem using the divergent-restricted bounded
  error bridge.
- `collatz_conjecture_meaningful_of_predictor_centeredDiv`
  in `AssumedCollatz/CollatzConditional.lean`:
  the predictor-facing meaningful theorem using the divergent-restricted
  centered-remainder bridge.
- `no_nontrivial_cycles` in `AssumedCollatz/CycleElimination.lean`:
  no nontrivial odd cycles exist, assuming `LowValuationDensityInput` and
  `MinCycleBound`. This is an appendix result, not part of the main path.
- `collatz_conjecture` in `AssumedCollatz/Main.lean`:
  the older unrestricted density-only theorem, retained as infrastructure for
  the appendix bridge layers.

## Public Inputs

The public assumption interfaces live in `AssumedCollatz/Axioms.lean`.

- `ValuationDensityAt (n k : ℕ)`:
  the expected asymptotic density formula at a single valuation threshold.
- `LowValuationDensityInput`:
  the bundled critical-path input requiring the `k = 2, 3, 4` density
  statements for every odd `n ≥ 3`.
- `LowValuationDensityInputDiv`:
  the divergent-restricted version used by the meaningful conditional theorem.
- `MinCycleBound`:
  an explicit appendix-only lower bound on odd cycle length.
- `CharSumCancellationInput`:
  an optional stronger appendix hypothesis for the route
  `character sums -> equidistribution -> low valuation density`.
- `PredictorContext` and predictor-facing bridge interfaces:
  semantic analytic assumptions and bridge consequences used to route analytic
  inputs into the meaningful conditional theorem stack.
- `EventualCriticalResidueSqrtInputDiv`, `EventualCriticalResidueBoundedErrorInputDiv`,
  `CriticalResidueDensityCenteredInputDiv`, `CriticalResidueDensityPoleInputDiv`,
  `CriticalResidueDensityFourierInputDiv`, `CenteredExceptionalOrbitSet`, and
  `ExceptionalOrbitSet`:
  divergent-restricted bridge targets in `AssumedCollatz/MagicPredictorBridge.lean`.

## File Structure

- `AssumedCollatz/Basic.lean`: assumption-free core definitions.
- `AssumedCollatz/Axioms.lean`: explicit assumption predicates and bundled inputs.
- `AssumedCollatz/Collatz.lean`: basic assumption-free orbit facts.
- `AssumedCollatz/BoundedOrbits.lean`: unconditional bounded-orbit structure theorems.
- `AssumedCollatz/CollatzConditional.lean`: meaningful conditional Collatz theorems.
- `AssumedCollatz/Counterexamples.lean`: sanity theorems refuting legacy unrestricted bridge inputs.
- `AssumedCollatz/Density.lean`: bundled low-valuation density input -> average valuation lower bound.
- `AssumedCollatz/OrbitDescent.lean`: average valuation bound -> orbit descent -> termination.
- `AssumedCollatz/BiasToZero.lean`: ambient Dirichlet-series bias-to-zero transform with one explicit external theorem axiom.
- `AssumedCollatz/Main.lean`: older unrestricted density-only theorem.
- `AssumedCollatz/MagicPredictorBridge.lean`: predictor-facing bridge layers and divergent-restricted bridge targets.
- `AssumedCollatz/WeylBound.lean`: appendix route, character sums -> residue equidistribution.
- `AssumedCollatz/Equidistribution.lean`: appendix route, equidistribution -> low-valuation density input.
- `AssumedCollatz/CycleElimination.lean`: appendix route, no nontrivial cycles from explicit extra inputs.

## Build

```bash
lake build
```

For a faster single-file check of the main bridge layer:

```bash
lake env lean AssumedCollatz/MagicPredictorBridge.lean
```
