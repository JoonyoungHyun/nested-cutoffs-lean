# Nested optimal cutoffs for the last success with a random number of observations

**Joonyoung Hyun** · December 2026 · Lean 4.19.0 · Mathlib v4.19.0

For the last-success problem with a random observation count, the optimal cutoffs decrease strictly to $1-e^{-1/\theta}$ when $0\le\nu<\theta$. The proof gives the first-order correction and shows $\gamma_{10}>0.654$ in the log-series record case.

[Research paper](paper/Nested_Cutoffs.pdf) · [TeX source](paper/Nested_Cutoffs.tex) · [Formal theorem](NestedVerification.lean)

The revised paper links the main Lean theorem and the proof of the tenth-cutoff bound. Lean uses differential comparisons for the sequential model where the paper uses beta moments. See the [AI disclosure](AI_DISCLOSURE.txt).

Start with [`Nested.verified`](NestedVerification.lean). It takes only the parameter
conditions θ > 0, ν ≥ 0 and ν < θ. Calendar assertions quantify over 0 < q < 1
and 0 ≤ t ≤ 1. The state variable is the remaining clock
u = −log(1 − q(1 − t)), with X(u) = 1 − exp(−u).

## What to check

The main theorem gives a single sequence γ with unique nonnegative indifference
clocks at k ≥ 1, strict decisions on either side, strict decrease, limit
x* = 1 − exp(−1/θ), and an eventual absolute error bounded by B/k² after
subtracting x* + exp(−1/θ)(θ − ν)x*/k. It gives the accepting rule in calendar
time, proves attainment for the renewal model, and includes γ₁₀ > 327/500
for θ = 1 and ν = 0. There is no numerical input to supply.

The main proof constructs the values directly in clock time. The prior and
arrival lemmas independently identify the kernel used by those values. To
audit this identification, inspect these declarations as well as the main
theorem. All names below are in the Nested namespace.

| File under NestedVerification/ | Declarations and arguments |
|---|---|
| Counts | `birth`, `countSum` prove the birth recursion and total mass one for shape a > 0. `partialMass a n u` counts j < n. |
| Priors | `prior_sum` normalizes both priors. `posterior` gives positive evidence and the conditional count law. `arrivalPosterior` cancels k/t for the kth arrival. `firstLaw` integrates the minimum density. `firstFactor` factors the joint density for a first arrival and j further trials. |
| Histories | `prior_nonneg` checks all prior weights. `simplex` multiplies successive minimum densities, including the final no-arrival factor. `historyFactor` gives the full ordered-time likelihood times the prior as a common factor times the count law. `marginalFirst` sums over j. `calendarKernel` proves the integral substitution with its no-arrival term. |
| Renewal | `itlim`, `fixed`, `solcont`, `rawD` construct bounded solutions via monotone iteration, dominated convergence and differentiation. `raw` extends the solution across zero to permit ordinary two-sided derivatives. |
| Raw, Order, ModelProof | `Params.model` discharges every field of Model. In particular `Params.strictB` and `Params.stein` use differential comparisons. No tilted-beta integration formula or strict variance hypothesis is required. |
| Marks | `Params.survivalSeries` sums conditional miss probabilities against the future count distribution. `Params.acceptLegal` and `Params.firstWinLimit` identify the auxiliary value as the win probability of accepting the first success. |
| Policy, Limit | `Params.lowerPlay`, `Params.optimal`, `Params.competitor` and `Params.calendarBellman` give the truncation estimate, attainment, convergence for competitors and calendar recursion. |
| Tenth | `upperOne` bounds the one-success ratio by u − X/(k+1) − 5X²/[4(k+1)(k+2)]. `tenth_proved` applies the resulting bound at an indifference clock. The main theorem obtains that clock and identifies γ₁₀. |

## Probability conventions and scope

Given j+1 points still to come after t, the uniform order-statistic model is
specified by its minimum density (j+1)/(1−t) times ((1−s)/(1−t))^j,
followed by the same rule after s with j points. The integrated CDF is
1 − ((1−s)/(1−t))^(j+1). For all n ordered arrivals from time zero,
`simplex` at j = 0 yields n! on the ordered region. Interpret these density
identities on increasing interior times. Past marks give multiplicative
factors independent of the number of unseen points under the independent
mark convention. At k ≥ 1 the posterior has shape k+ν. The atom for no
future trial is exp(−(k+ν)u). The log-series prior has no mass at zero,
using Lean's real division convention for its zero term.

`Rule` takes the past list of clock times and Boolean marks, the count k
before the new arrival, and its clock time. On a success it chooses whether
to accept trial k+1, whose success probability is θ/(k+θ). The greedy
rule accepts ties. A failed trial always advances to the next state.
`play` permits selection among the next n trials. After acceptance the full
survival probability still applies. `Legal` requires interval integrability
of the weighted finite-depth return at every history. The greedy rule is
proved legal. The error bound for it is at most 1 − partialMass, which
tends to zero. Every legal rule has a limiting score bounded by the greedy
score. The conclusions concern post-observation states k ≥ 1.

The formal input is a sequential density model with independent Bernoulli
branches. Lean does not construct a separate probability space of labelled
IID points, push it through sorting, or prove a correspondence with all
filtration-based stopping times. Those identifications would be additional
theorems. The proof also does not establish the manuscript's literal
tilted-beta distribution representation. Its needed inequalities are
proved directly. No claim about historical priority is made here.

## Reproduce

From the repository root, with elan and Git installed, run

    lake update
    lake exe cache get
    lake build
    lake env bash check.sh

The last command recompiles each local module in order into a temporary
directory and prints axiom dependencies. The [compiler log](check.log) records
the direct check.sh run using the pinned toolchain and an existing Mathlib
cache on LEAN_PATH. No compiled project binaries are needed. Check the
sources against SHA256SUMS with `sha256sum -c SHA256SUMS`. The original
conditional theorems are retained for comparison. Use `Nested.verified`
for the strengthened result.

## Citation

Use [CITATION.cff](CITATION.cff) for the software. For the research note, use the following BibTeX entry.

```bibtex
@misc{Hyun2026NestedCutoffs,
  author = {Joonyoung Hyun},
  title  = {Nested optimal cutoffs for the last success with a random number of observations},
  year   = {2026},
  note   = {Research note},
  url    = {https://github.com/JoonyoungHyun/nested-cutoffs-lean/blob/main/paper/Nested_Cutoffs.pdf}
}
```

When citing a specific proof, include the commit hash and [`Nested.verified`](NestedVerification.lean).

## License

Copyright © 2026 Joonyoung Hyun.

The Lean proofs, scripts, and repository documentation are licensed under [Apache 2.0](LICENSE). The [paper](paper/Nested_Cutoffs.pdf) and its [LaTeX source](paper/Nested_Cutoffs.tex) are licensed under [CC BY 4.0](PAPER-LICENSE.txt). Give appropriate credit, link to the [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes.

## Related research

[Even-horizon cutoffs for a Bernoulli random walk](https://github.com/JoonyoungHyun/even-horizon-lean)
