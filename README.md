# Closed-form resolvent and dual-energy calculus in Lean

A mathlib-only library for real Hilbert form domains, shifted variational solutions, and their high-shift regularizations.

## Mathematical interface

Let V be a real Hilbert space, H an inner-product space, and Y a second inner-product space. The inputs are a bounded symmetric nonnegative form B on V, a bounded map J : V → Y, and a bounded mass map M : V → H with dense range. They satisfy

- c‖v‖² ≤ B(v,v) + ‖Jv‖² for some c > 0;
- ‖Mv‖² ≤ B(v,v).

For q > 0, put K_q(u,v) = B(u,v) + q⟨Ju,Jv⟩ - ⟨Mu,Mv⟩. The library uses mathlib's Lax–Milgram theorem to construct the shifted solutions, not a stipulated family of resolvents.

## What is proved?

* **GraphEnergy:** Coercivity of the q-weighted form, existence and uniqueness of the variational solution, and the quadratic variational maximum formula.
* **MassGraph:** The relation associated with K_q is symmetric, accretive and equals its adjoint relation. With dense M it is single-valued. Its shifted equation has a solution for every mass-space input.
* **MassFamily:** A continuous linear mass-space resolvent R_z with ‖R_z h‖ ≤ ‖h‖/z, the two-parameter resolvent identity, and dense range when H is complete.
* **AbelForm:** Variational minimizers u_n for K_q(v,v) + (n+1)‖Mv-Mu‖² are Cauchy in the original form norm. If M is injective, u_n converges to u, and the high-shift Abel form identity recovers K_q(u,w).
* **DualCurrent:** For a bounded linear load ℓ on V, the mass-space regularization r_n satisfies ⟨r_n,Mv⟩ = ℓ(u_n(v)). Its discounted quadratic energy ⟨r_n,R_z r_n⟩ is bounded above by the original form-dual energy and converges to it when M is injective.

The last two files operate on the original Hilbert form domain and require no stochastic-process semantics. In particular, a form-dual source is not assumed to be a pathwise event or an integrable random variable. The package is not a construction of a Markov process, a generalized Dirichlet form with nonsymmetric dynamics, or a proof of validity of a specific physical model. See the individual Lean statements for completeness and injectivity hypotheses.

## Build and import

With Lean 4.37.1 and the dependency revisions locked in `lake-manifest.json`:

```sh
lake exe cache get
lake build ClosedForm:elabArts
lake env lean Audit.lean
```

`import ClosedForm` exposes the API, all within the ClosedForm namespace. Audit.lean has a separately type-checked consumer example of the dual-energy limit.

## Provenance and license

Maintainer: Bo Zhou. Substantial AI assistance (Astra agents) in mathematical development, formal proofs and packaging. This package extracts existing machine-checked modules GraphEnergy, MassGraph, the resolvent portions of DotAdapter and MassFamily, AbelForm, and DualCurrent. The extraction removes unrelated application imports, the original passage derivative and semigroup-generation adapters, and uses a plain positive-real subtype for the resolvent parameter. It does not redistribute upstream source files. The result formalizes classical Hilbert-form, variational and resolvent techniques; no priority claim for the underlying techniques is made.

Project source is Apache-2.0 (see LICENSE). The only direct package dependency, mathlib, is separately distributed under Apache-2.0; the checked-in manifest locks all of its transitive dependencies.

