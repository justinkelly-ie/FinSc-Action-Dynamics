module FinScActionDynamics.ParticleAndNuclear

import FinScPhysics

%default total

--------------------------------------------------------------------------------
-- LAW 41: CHIRAL ANOMALY & ATIYAH-SINGER INDEX
--------------------------------------------------------------------------------

public export
chiralDiracIndex : (leftModes, rightModes : Nat) -> BoxInt
chiralDiracIndex nL nR = cast nL - cast nR

public export
axialCurrentDivergence : (mass, j5, qTop : BoxInt) -> BoxInt
axialCurrentDivergence mass j5 qTop = 2 * mass * j5 + 2 * qTop

public export
isAtiyahSingerMatched : (nL, nR : Nat) -> (qTop : BoxInt) -> Bool
isAtiyahSingerMatched nL nR qTop =
  (chiralDiracIndex nL nR == qTop) && (traceNested gradeFlip5 == 0)

public export
law41ChiralAnomalyOk : Bool
law41ChiralAnomalyOk =
  isAtiyahSingerMatched 3 1 2 &&
  (axialCurrentDivergence 0 5 2 == 4)

public export
0 prfLaw41_ChiralAnomalyAndAtiyahSingerIndex : FinScActionDynamics.ParticleAndNuclear.law41ChiralAnomalyOk = True
prfLaw41_ChiralAnomalyAndAtiyahSingerIndex = Refl

--------------------------------------------------------------------------------
-- LAW 42: HIGGS QUARTIC VACUUM STABILITY & W BOSON MASS
--------------------------------------------------------------------------------

public export
higgsQuarticPotentialProp : (lam, vevSq, phiSq : Proportion) -> Proportion
higgsQuarticPotentialProp lam vevSq phiSq =
  let halfVev = mulProportion (MkProportion 1 2) vevSq
      diff    = subProportion phiSq halfVev
  in mulProportion lam (mulProportion diff diff)

public export
wBosonMassSqProp : (gCoupling, vevSq : Proportion) -> Proportion
wBosonMassSqProp g vevSq =
  mulProportion (MkProportion 1 4) (mulProportion (mulProportion g g) vevSq)

public export
law42HiggsMassOk : Bool
law42HiggsMassOk =
  let vMin = higgsQuarticPotentialProp (MkProportion 1 8) (MkProportion 246 1) (MkProportion 123 1)
      mwSq = wBosonMassSqProp (MkProportion 2 3) (MkProportion 246 1)
  in (vMin == MkProportion 0 1) &&
     (mwSq == MkProportion 246 9)

public export
0 prfLaw42_HiggsVacuumMinimumAndWBosonMass : FinScActionDynamics.ParticleAndNuclear.law42HiggsMassOk = True
prfLaw42_HiggsVacuumMinimumAndWBosonMass = Refl

--------------------------------------------------------------------------------
-- LAW 43: CKM QUARK FLAVOR MIXING UNITARITY (`isMagicBoxOn`)
--------------------------------------------------------------------------------

public export
ckmProbabilityBox : Box (Box BoxInt (Fin 3)) (Fin 3)
ckmProbabilityBox =
  fromListNestedBox
    [ (FZ, FZ, 9484), (FZ, FS FZ, 515), (FZ, FS (FS FZ), 1)
    , (FS FZ, FZ, 515), (FS FZ, FS FZ, 9468), (FS FZ, FS (FS FZ), 17)
    , (FS (FS FZ), FZ, 1), (FS (FS FZ), FS FZ, 17), (FS (FS FZ), FS (FS FZ), 9982)
    ]

public export
law43CKMUnitarityOk : Bool
law43CKMUnitarityOk =
  let dom : Box BoxInt (Fin 3)
      dom = tabulateFinBox (\_ => 1)
  in isMagicBoxOn dom 10000 ckmProbabilityBox

public export
0 prfLaw43_CKMFlavorUnitarityMagicBox : FinScActionDynamics.ParticleAndNuclear.law43CKMUnitarityOk = True
prfLaw43_CKMFlavorUnitarityMagicBox = Refl

--------------------------------------------------------------------------------
-- LAW 44: JARLSKOG CP-VIOLATION INVARIANT
--------------------------------------------------------------------------------

public export
jarlskogInvariantProp : Proportion
jarlskogInvariantProp = MkProportion 30 1000000

public export
isCPViolatingProp : Proportion -> Bool
isCPViolatingProp j = propGt j (MkProportion 0 1)

public export
law44JarlskogOk : Bool
law44JarlskogOk =
  isCPViolatingProp jarlskogInvariantProp &&
  (jarlskogInvariantProp == MkProportion 3 100000)

public export
0 prfLaw44_JarlskogCPViolationStrictlyPositive : FinScActionDynamics.ParticleAndNuclear.law44JarlskogOk = True
prfLaw44_JarlskogCPViolationStrictlyPositive = Refl

--------------------------------------------------------------------------------
-- LAW 45: NEUTRINO 3-FLAVOR PMNS OSCILLATION CONSERVATION
--------------------------------------------------------------------------------

public export
pmnsStepMatrix : Box (Box BoxInt (Fin 3)) (Fin 3)
pmnsStepMatrix =
  fromListNestedBox
    [ (FZ, FZ, 1), (FZ, FS FZ, 8)
    , (FS FZ, FZ, 8), (FS FZ, FS FZ, 1)
    , (FS (FS FZ), FS (FS FZ), 9)
    ]

public export
stepNeutrinoBeam : Box BoxInt (Fin 3) -> Box BoxInt (Fin 3)
stepNeutrinoBeam = actNestedR pmnsStepMatrix

public export
law45NeutrinoPMNSOk : Bool
law45NeutrinoPMNSOk =
  let dom  : Box BoxInt (Fin 3)
      dom  = tabulateFinBox (\_ => 1)
      beam : Box BoxInt (Fin 3)
      beam = fromSeqBox {n = 3} [1, 0, 0]
      nxt  = stepNeutrinoBeam beam
  in isMagicBoxOn dom 9 pmnsStepMatrix &&
     (nxt == fromSeqBox {n = 3} [1, 8, 0]) &&
     (totalMassBox nxt == 9 * totalMassBox beam)

public export
0 prfLaw45_NeutrinoOscillationProbabilityConservation : FinScActionDynamics.ParticleAndNuclear.law45NeutrinoPMNSOk = True
prfLaw45_NeutrinoOscillationProbabilityConservation = Refl

--------------------------------------------------------------------------------
-- LAW 46: QCD LINEAR CONFINEMENT & REGGE TRAJECTORY LINEARITY
--------------------------------------------------------------------------------

public export
linearConfinementPot : (sigma : BoxInt) -> (dist : Nat) -> BoxInt
linearConfinementPot sigma dist = sigma * cast dist

public export
reggeSpinFromMass : (alpha0, alphaPrime, mass : Nat) -> Nat
reggeSpinFromMass alpha0 alphaPrime mass = alpha0 + alphaPrime * mass * mass

public export
law46QCDReggeOk : Bool
law46QCDReggeOk =
  (linearConfinementPot 10 5 == 50) &&
  (reggeSpinFromMass 0 1 2 * 16 == reggeSpinFromMass 0 1 4 * 4)

public export
0 prfLaw46_QCDStringTensionAndReggeTrajectoryLinearity : FinScActionDynamics.ParticleAndNuclear.law46QCDReggeOk = True
prfLaw46_QCDStringTensionAndReggeTrajectoryLinearity = Refl

--------------------------------------------------------------------------------
-- LAW 47: CONSTRUCTIVE BARYOGENESIS PAIR ANNIHILATION & ASYMMETRY
--------------------------------------------------------------------------------

public export
annihilateBaryonPairs : (bPos, bNeg, nPhotons : BoxInt) -> (BoxInt, BoxInt, BoxInt)
annihilateBaryonPairs bPos bNeg nPhotons =
  let pairs = min bPos bNeg
  in (bPos - pairs, bNeg - pairs, nPhotons + 2 * pairs)

public export
baryonAsymmetryProp : (bPos, bNeg, nPhotons : BoxInt) -> Proportion
baryonAsymmetryProp bPos bNeg nPhotons = safeAffineProp (bPos - bNeg) nPhotons

public export
law47BaryogenesisOk : Bool
law47BaryogenesisOk =
  case annihilateBaryonPairs 101 100 0 of
    (p1, n1, g1) =>
      (p1 == 1) && (n1 == 0) && (g1 == 200) &&
      (baryonAsymmetryProp p1 n1 g1 == MkProportion 1 200)

public export
0 prfLaw47_BaryogenesisChargeAndQuantaConservation : FinScActionDynamics.ParticleAndNuclear.law47BaryogenesisOk = True
prfLaw47_BaryogenesisChargeAndQuantaConservation = Refl

--------------------------------------------------------------------------------
-- LAW 48: TRIPLE-ALPHA NUCLEOSYNTHESIS (`3 He-4 -> C-12`)
--------------------------------------------------------------------------------

public export
tripleAlphaNucleonResidual : (he4Count, c12Count : BoxInt) -> BoxInt
tripleAlphaNucleonResidual he4Count c12Count = 4 * he4Count - 12 * c12Count

public export
law48TripleAlphaOk : Bool
law48TripleAlphaOk =
  let nuc : Box BoxInt (Fin 2)
      nuc = fromSeqBox {n = 2} [4, 12]
      rxn : Box BoxInt (Fin 2)
      rxn = fromSeqBox {n = 2} [3, -1]
  in (tripleAlphaNucleonResidual 3 1 == 0) &&
     ((nuc <.> rxn) == MkBoxInt 0)

public export
0 prfLaw48_TripleAlphaCarbon12NucleonBalance : FinScActionDynamics.ParticleAndNuclear.law48TripleAlphaOk = True
prfLaw48_TripleAlphaCarbon12NucleonBalance = Refl

--------------------------------------------------------------------------------
-- LAW 49: IRON-56 PEAK NUCLEAR BINDING PER NUCLEON
--------------------------------------------------------------------------------

||| Integer-scaled semi-empirical binding score per nucleon (peaking at Fe-56).
public export
nuclearBindingPerNucleon : (zProtons, aMass : BoxInt) -> BoxInt
nuclearBindingPerNucleon z a =
  if a <= 0 then 0
  else let surfPerNuc = 450 `div` (a + 4)
           coulPerNuc = (12 * z * (z - 1)) `div` (a * 10 + 1)
           asymPerNuc = (232 * (a - 2 * z) * (a - 2 * z)) `div` (a * a * 10 + 1)
       in 158 - surfPerNuc - coulPerNuc - asymPerNuc

public export
law49Iron56PeakOk : Bool
law49Iron56PeakOk =
  let bFe56 = nuclearBindingPerNucleon 26 56
      bC12  = nuclearBindingPerNucleon 6 12
      bU238 = nuclearBindingPerNucleon 92 238
  in (bFe56 > bC12) && (bFe56 > bU238)

public export
0 prfLaw49_Iron56PeakBindingDominance : FinScActionDynamics.ParticleAndNuclear.law49Iron56PeakOk = True
prfLaw49_Iron56PeakBindingDominance = Refl

--------------------------------------------------------------------------------
-- LAW 50: MACROMOLECULAR HOMOCHIRALITY & PEPTIDE CONDENSATION
--------------------------------------------------------------------------------

public export
invertEnantiomerChain : Box SignedBit (Fin n) -> Box SignedBit (Fin n)
invertEnantiomerChain = negateBox

public export
isHomochiralLChain : Box SignedBit (Fin n) -> Bool
isHomochiralLChain = allBox (\_, w => w == PosBit)

public export
peptideChainMass : Box BoxInt (Fin n) -> BoxInt
peptideChainMass masses =
  let k = boxNonZeroCount masses
  in if k <= 1 then totalMassBox masses else totalMassBox masses - 18 * cast (minus k 1)

public export
law50HomochiralityOk : Bool
law50HomochiralityOk =
  let chainL : Box SignedBit (Fin 3)
      chainL = tabulateFinBox (\_ => PosBit)
      chainD = invertEnantiomerChain chainL
      pep    : Box BoxInt (Fin 2)
      pep    = fromSeqBox {n = 2} [89, 75]
  in isHomochiralLChain chainL &&
     not (isHomochiralLChain chainD) &&
     (invertEnantiomerChain chainD == chainL) &&
     (peptideChainMass pep == 146)

public export
0 prfLaw50_HomochiralityInversionAndPeptideCondensation : FinScActionDynamics.ParticleAndNuclear.law50HomochiralityOk = True
prfLaw50_HomochiralityInversionAndPeptideCondensation = Refl

--------------------------------------------------------------------------------
-- LAW 51: OREGONATOR AUTOCATALYTIC CHEMICAL OSCILLATION
--------------------------------------------------------------------------------

public export
stepOregonator : Box BoxInt (Fin 3) -> Box BoxInt (Fin 3)
stepOregonator st =
  let x  = lookupBox FZ st
      y  = lookupBox (FS FZ) st
      z  = lookupBox (FS (FS FZ)) st
      dx : BoxInt; dx = if y < 10 then 20 else (-15)
      dy : BoxInt; dy = if z > 10 then 12 else (-6)
      dz : BoxInt; dz = if x > 25 then 10 else (-5)
  in fromSeqBox {n = 3} [max 0 (x + dx), max 0 (y + dy), max 0 (z + dz)]

public export
law51OregonatorOk : Bool
law51OregonatorOk =
  let s0 : Box BoxInt (Fin 3)
      s0 = fromSeqBox {n = 3} [10, 4, 2]
      s1 = stepOregonator s0
      s2 = stepOregonator s1
  in (lookupBox FZ s1 > lookupBox FZ s0) &&
     (lookupBox FZ s2 > lookupBox FZ s1)

public export
0 prfLaw51_OregonatorAutocatalyticOscillationSwitch : FinScActionDynamics.ParticleAndNuclear.law51OregonatorOk = True
prfLaw51_OregonatorAutocatalyticOscillationSwitch = Refl

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkParticlePart1 : Bool
checkParticlePart1 =
  law41ChiralAnomalyOk && law42HiggsMassOk && law43CKMUnitarityOk && law44JarlskogOk

public export
checkParticlePart2 : Bool
checkParticlePart2 =
  law45NeutrinoPMNSOk && law46QCDReggeOk && law47BaryogenesisOk && law48TripleAlphaOk

public export
checkParticlePart3 : Bool
checkParticlePart3 =
  law49Iron56PeakOk && law50HomochiralityOk && law51OregonatorOk

public export
checkParticleNuclearLaws : Bool
checkParticleNuclearLaws = checkParticlePart1 && checkParticlePart2 && checkParticlePart3
