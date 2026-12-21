module FinScActionDynamics.EmpiricalCatalog

import FinScPhysics

%default total

--------------------------------------------------------------------------------
-- EXACT RATIONAL EMPIRICAL BENCHMARK INTERVALS `(nominal, lower, upper)`
--------------------------------------------------------------------------------

||| `(nominal, lower, upper)` exact rational benchmark interval using Layer 3 `Proportion`.
public export
EmpiricalInterval : Type
EmpiricalInterval = (Proportion, Proportion, Proportion)

public export
isValidEmpiricalInterval : EmpiricalInterval -> Bool
isValidEmpiricalInterval (nom, lo, hi) =
  isValidProportion nom && isValidProportion lo && isValidProportion hi &&
  propLe lo nom && propLe nom hi

public export
withinEmpiricalInterval : Proportion -> EmpiricalInterval -> Bool
withinEmpiricalInterval modelVal (_, lo, hi) =
  propLe lo modelVal && propLe modelVal hi

public export
relativeErrorProp : Proportion -> EmpiricalInterval -> Proportion
relativeErrorProp modelVal (nom, _, _) =
  let diff = subProportion modelVal nom
  in divProportion (MkProportion (abs diff.propNum) diff.propDen) nom

public export
quadranceErrorProp : Proportion -> EmpiricalInterval -> Proportion
quadranceErrorProp modelVal (nom, _, _) =
  let diff = subProportion modelVal nom
  in mulProportion diff diff

public export
matchesWithinTolerance : Proportion -> EmpiricalInterval -> Proportion -> Bool
matchesWithinTolerance modelVal emp eps = propLe (relativeErrorProp modelVal emp) eps

--------------------------------------------------------------------------------
-- CODATA 2022 / CERN PDG 2024 / PLANCK 2018 REFERENCE BENCHMARKS
--------------------------------------------------------------------------------

||| CODATA 2022 Proton-to-Electron Mass Ratio: `m_p / m_e = 1836.15267343(11)`.
public export
protonElectronMassRatio : EmpiricalInterval
protonElectronMassRatio =
  ( MkProportion 183615267343 100000000
  , MkProportion 183615267232 100000000
  , MkProportion 183615267454 100000000 )

||| CODATA 2022 Muon-to-Electron Mass Ratio: `m_mu / m_e = 206.7682830(46)`.
public export
muonElectronMassRatio : EmpiricalInterval
muonElectronMassRatio =
  ( MkProportion 2067682830 10000000
  , MkProportion 2067682784 10000000
  , MkProportion 2067682876 10000000 )

||| CODATA 2022 Inverse Fine Structure Constant: `alpha^{-1} = 137.035999084(21)`.
public export
inverseFineStructureConstant : EmpiricalInterval
inverseFineStructureConstant =
  ( MkProportion 137035999084 1000000000
  , MkProportion 137035999063 1000000000
  , MkProportion 137035999105 1000000000 )

||| CERN LHC / PDG 2024 Electroweak Boson Mass Ratio: `m_W / m_Z = 0.881446(16)`.
public export
electroweakBosonMassRatio : EmpiricalInterval
electroweakBosonMassRatio =
  ( MkProportion 881446 1000000
  , MkProportion 881280 1000000
  , MkProportion 881600 1000000 )

||| Planck 2018 Cosmic Inflation Scalar Spectral Index: `n_s = 0.9649(42)`.
public export
cosmicInflationSpectralIndex : EmpiricalInterval
cosmicInflationSpectralIndex =
  ( MkProportion 9649 10000
  , MkProportion 9607 10000
  , MkProportion 9691 10000 )

||| General Relativity Mercury Perihelion Precession: `42.9799(9)` arcsec/century.
public export
mercuryPerihelionPrecessionArcsec : EmpiricalInterval
mercuryPerihelionPrecessionArcsec =
  ( MkProportion 429799 10000
  , MkProportion 429790 10000
  , MkProportion 429808 10000 )

||| Relativistic White-Dwarf Chandrasekhar Mass Limit: `1.435(25) M_sun`.
public export
chandrasekharSolarMassLimit : EmpiricalInterval
chandrasekharSolarMassLimit =
  ( MkProportion 1435 1000
  , MkProportion 1410 1000
  , MkProportion 1460 1000 )

||| CODATA 2022 Superconducting Magnetic Flux Quantum `Phi_0 = h / (2e)` in `10^-15 Wb`.
public export
superconductingFluxQuantumWb15 : EmpiricalInterval
superconductingFluxQuantumWb15 =
  ( MkProportion 2067833848 1000000000
  , MkProportion 2067833847 1000000000
  , MkProportion 2067833849 1000000000 )

||| Fermilab / PDG 2024 Muon Anomalous Magnetic Moment `a_mu = 116592059(22) x 10^-11`.
public export
muonAnomalousMagneticMoment : EmpiricalInterval
muonAnomalousMagneticMoment =
  ( MkProportion 116592059 100000000000
  , MkProportion 116592037 100000000000
  , MkProportion 116592081 100000000000 )

||| Parallel-Plate Casimir Pressure Distance Exponent: `4.00(5)`.
public export
casimirForceDistanceExponent : EmpiricalInterval
casimirForceDistanceExponent =
  ( MkProportion 400 100
  , MkProportion 395 100
  , MkProportion 405 100 )

--------------------------------------------------------------------------------
-- COMPILE-TIME QTT 0 INTERVAL AUDITS
--------------------------------------------------------------------------------

public export
empiricalIntervalsPart1Ok : Bool
empiricalIntervalsPart1Ok =
  isValidEmpiricalInterval protonElectronMassRatio &&
  isValidEmpiricalInterval muonElectronMassRatio &&
  isValidEmpiricalInterval inverseFineStructureConstant &&
  isValidEmpiricalInterval electroweakBosonMassRatio &&
  isValidEmpiricalInterval cosmicInflationSpectralIndex

public export
empiricalIntervalsPart2Ok : Bool
empiricalIntervalsPart2Ok =
  isValidEmpiricalInterval mercuryPerihelionPrecessionArcsec &&
  isValidEmpiricalInterval chandrasekharSolarMassLimit &&
  isValidEmpiricalInterval superconductingFluxQuantumWb15 &&
  isValidEmpiricalInterval muonAnomalousMagneticMoment &&
  isValidEmpiricalInterval casimirForceDistanceExponent

public export
empiricalIntervalsValidOk : Bool
empiricalIntervalsValidOk = empiricalIntervalsPart1Ok && empiricalIntervalsPart2Ok

public export
0 prfEmpiricalCatalogIntervalsValid : FinScActionDynamics.EmpiricalCatalog.empiricalIntervalsValidOk = True
prfEmpiricalCatalogIntervalsValid = Refl

public export
empiricalZeroErrorAtNominalOk : Bool
empiricalZeroErrorAtNominalOk =
  withinEmpiricalInterval (fst protonElectronMassRatio) protonElectronMassRatio &&
  (relativeErrorProp (fst inverseFineStructureConstant) inverseFineStructureConstant == MkProportion 0 1) &&
  (quadranceErrorProp (fst cosmicInflationSpectralIndex) cosmicInflationSpectralIndex == MkProportion 0 1) &&
  matchesWithinTolerance (MkProportion 965 1000) cosmicInflationSpectralIndex (MkProportion 1 100) &&
  withinEmpiricalInterval (MkProportion 4 1) casimirForceDistanceExponent

public export
0 prfEmpiricalZeroErrorAtNominal : FinScActionDynamics.EmpiricalCatalog.empiricalZeroErrorAtNominalOk = True
prfEmpiricalZeroErrorAtNominal = Refl

public export
checkEmpiricalCatalog : Bool
checkEmpiricalCatalog =
  empiricalIntervalsValidOk && empiricalZeroErrorAtNominalOk
