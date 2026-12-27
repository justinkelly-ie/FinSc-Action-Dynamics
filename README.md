---
title: FinSc-Action-Dynamics README
---

# FinSc-Action-Dynamics

**Layer 5 Constructive Laws of Physics & Empirical Benchmarks built directly on `FinSc-Box`, `FinSc-SpaceTime`, `FinSc-Lens`, and `FinSc-Physics` — zero new `data`/`record` types, zero floating-point arithmetic, and zero Category Theory wrappers.**

Placed intentionally **above** the fast 4-layer core build (`FinSc-Box -> FinSc-SpaceTime -> FinSc-Lens -> FinSc-Physics`), `FinSc-Action-Dynamics` houses **91 named constructive physical laws** and **10 CODATA/PDG/Fermilab/Planck empirical benchmark intervals**, each paired with a compile-time `QTT 0` `Refl` witness and verified by `FinSc-Action-Dynamics-Wiki`.

## Modules (91 Laws + 10 Empirical Benchmarks)

- `FinScActionDynamics.ActionMechanics` (Laws 1–8c): Stationary action cancellation, geodesic least action, Noether momentum, symplectic leapfrog vs contact dissipation, chromogeometric triad & companion spread matrix, rational Kepler 3rd law, rational Snell refraction, 3-torus minimum-image wrap & pairwise 2-body momentum conservation, galactic core+halo crossover & rotation asymptote, projective multi-lens gravitational deflection.
- `FinScActionDynamics.ElectromagnetismAndWaves` (Laws 9–14): Poynting energy continuity & toroidal closure, potential drop & plaquette gauge invariance + closed-surface solenoidal cancellation, electric-magnetic quarter-turn duality, relativistic `(2+1)D` traceless EM matrix & boost invariance, dielectric interface & optical transfer stack determinants, transverse-traceless gravitational wave shear & quadrupole loss, London & Casimir-Polder dispersion, multipole `PolyNumber` superposition & derivative, inverse-quartic Casimir parallel-plate pressure, Alfvén MHD speed & flux freezing, plasma recombination decoupling.
- `FinScActionDynamics.ThermodynamicsAndInfo` (Laws 15–22): Multi-sector Helmholtz free energy, temperature-expansion `PolyNumber` & Legendre derivative, monotone entropic cascade telescoping, Jarzynski work inequality, subsystem partition factorization & mean-energy additivity, Crooks fluctuation reversal, Onsager reciprocity & entropy production, Landauer erasure conservation, Kraft-McMillan prefix & Stern-Brocot depth, Callan-Symanzik beta drag & Fisher quadrance, 2x2 plaquette RG coarse-graining & multi-block cyclic work-heat balance.
- `FinScActionDynamics.QuantumAndSpin` (Laws 23–29): Born-rule rational projection, ensemble purity & magic trace channels, QTT `1` single-copy readout & algebraic no-cloning obstruction, Pauli exclusion antisymmetric wedge & Fermi-Dirac occupation, Bohmian quantum potential, quantum teleportation 4-syndrome restoration, Hadamard involution & Bell entanglement, Clifford gate conjugation & stabilizers, 2-qubit Deutsch-Jozsa interference, Jaynes-Cummings Rabi splitting quadrance (`4 g^2 (n + 1)`), bispinor density & planar boost chain, chiral grade-5 projectors & universal Weyl spread persistence, gauge-covariant shear coupling, 1-loop Dyson QED running coupling.
- `FinScActionDynamics.CondensedAndLattice` (Laws 30–40): Gaussian link Wilson loop gauge invariance, QTT `1` linear bilateral flux transfer conservation, `Fin 3` traceless `SU(3)` color-generator commutator algebra, quantized plaquette flux, parity-odd Chern-Simons photon mass, bulk-edge $\mathbb{Z}_2$ parity correspondence, Kitaev toric code string endpoint annihilation, fractional quantum Hall anyons, dissipationless Hall viscosity, Landauer-Büttiker conduction, superconducting flux quantization & Josephson phase, BCS gap, D2Q9 lattice fluid conservation.
- `FinScActionDynamics.ParticleAndNuclear` (Laws 41–51): Chiral anomaly & Atiyah-Singer index, Higgs quartic vacuum & W boson mass, 1-loop Schwinger magnetic anomaly, CKM flavor unitarity magic box, Jarlskog CP violation, neutrino PMNS oscillation, QCD string tension & Regge linearity, `SU(3)` color-singlet confinement, constituent multiquark valence (`X(3872)`, `P_c^+`), universal Mandelstam sum & 2D/3D spatial buckling, constructive baryogenesis, triple-alpha & alpha-ladder nucleosynthesis (`C-12 -> Mg-24`), Iron-56 peak binding & cubic shell `PolyNumber`, macromolecular homochirality, Oregonator oscillation.
- `FinScActionDynamics.GravityAndCosmology` (Laws 52–60b): Chandrasekhar & TOV limits, Kerr ergosphere & Penrose extraction, Hawking-Page transition, Hawking horizon evaporation, unitary Page entropy curve, Bekenstein-Hawking holographic saturation, relativistic `(3+1)D` fluid stress-energy trace, Ryu-Takayanagi entanglement area, spin-edge triad admissibility & area-preserving rewiring, DeWitt supermetric & Wheeler-DeWitt constraint, cosmological sparse `Space 1` wave light-cone, cosmic genesis (`0 = +amp - amp`) & parameter-free `3+1D` freeze-out, slow-roll cosmic inflation (`n_s`, `r`).
- `FinScActionDynamics.EmpiricalCatalog`: Exact rational `Proportion` intervals for `m_p/m_e`, `m_mu/m_e`, `alpha^{-1}`, `m_W/m_Z`, `n_s`, Mercury perihelion precession, Chandrasekhar mass limit, superconducting flux quantum `Phi_0`, muon anomalous magnetic moment `a_mu`, and Casimir distance exponent.
- `FinScActionDynamics`: Public Layer 5 re-export facade.

## Building & Verification

```bash
idris2 --build finsc-action-dynamics.ipkg
idris2 --install finsc-action-dynamics.ipkg

cd ../FinSc-Action-Dynamics-Wiki
idris2 --build finsc-action-dynamics-wiki.ipkg
./build/exec/finsc-action-dynamics-wiki
```
