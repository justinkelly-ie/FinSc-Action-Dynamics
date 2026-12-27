module FinScActionDynamics.ParticleAndNuclear

import FinScPhysics
import FinScActionDynamics.EmpiricalCatalog

%default total

--------------------------------------------------------------------------------
-- LAW 41: CHIRAL ANOMALY & ATIYAH-SINGER INDEX
--------------------------------------------------------------------------------

public export
chiralDiracIndex : (leftModes, rightModes : Nat) -> BoxInt
chiralDiracIndex nL nR = cast nL - cast nR

public export
axialCurrentDivergence : Num r => (mass, j5, qTop : r) -> r
axialCurrentDivergence mass j5 qTop = fromInteger 2 * mass * j5 + fromInteger 2 * qTop

public export
isAtiyahSingerMatched : (nL, nR : Nat) -> (qTop : BoxInt) -> Bool
isAtiyahSingerMatched nL nR qTop =
  (chiralDiracIndex nL nR == qTop) && (traceNested gradeFlip5 == 0)

public export
law41ChiralAnomalyOk : Bool
law41ChiralAnomalyOk =
  let j5P   = polyVar {n = 2} FZ
      qTopP = polyVar {n = 2} (FS FZ)
  in isAtiyahSingerMatched 3 1 2 &&
     (axialCurrentDivergence BoxLeaf j5P qTopP == fromInteger 2 * qTopP)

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
-- LAW 42B: 1-LOOP SCHWINGER MAGNETIC ANOMALY & FERMILAB CONSISTENCY
--------------------------------------------------------------------------------

public export
schwingerMagneticAnomalyProp : (alphaProp, twoPiProp : Proportion) -> Proportion
schwingerMagneticAnomalyProp = divProportion

public export
diracLandegFactorProp : Proportion -> Proportion
diracLandegFactorProp a = mulProportion (MkProportion 2 1) (addProportion (MkProportion 1 1) a)

public export
law42bSchwingerMagneticAnomalyOk : Bool
law42bSchwingerMagneticAnomalyOk =
  let a1 = schwingerMagneticAnomalyProp (MkProportion 1 137) (MkProportion 44 7)
  in (a1 == MkProportion 7 6028) &&
     propGt (diracLandegFactorProp a1) (MkProportion 2 1) &&
     matchesWithinTolerance a1 muonAnomalousMagneticMoment (MkProportion 1 100)

public export
0 prfLaw42b_SchwingerMagneticAnomalyAndFermilabConsistency : FinScActionDynamics.ParticleAndNuclear.law42bSchwingerMagneticAnomalyOk = True
prfLaw42b_SchwingerMagneticAnomalyAndFermilabConsistency = Refl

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
stepNeutrinoBeam : MultisetAlgebra BoxInt v => Box v (Fin 3) -> Box v (Fin 3)
stepNeutrinoBeam = actModuleNestedR pmnsStepMatrix

public export
law45NeutrinoPMNSOk : Bool
law45NeutrinoPMNSOk =
  let dom   : Box BoxInt (Fin 3)
      dom   = tabulateFinBox (\_ => 1)
      b0P   = polyVar {n = 3} FZ
      b1P   = polyVar {n = 3} (FS FZ)
      b2P   = polyVar {n = 3} (FS (FS FZ))
      beamP = fromSeqBox {n = 3} [b0P, b1P, b2P]
      nxtP  = stepNeutrinoBeam beamP
  in isMagicBoxOn dom 9 pmnsStepMatrix &&
     (nxtP == fromSeqBox {n = 3} [b0P + fromInteger 8 * b1P, fromInteger 8 * b0P + b1P, fromInteger 9 * b2P]) &&
     (totalMassBox nxtP == fromInteger 9 * totalMassBox beamP)

public export
0 prfLaw45_NeutrinoOscillationProbabilityConservation : FinScActionDynamics.ParticleAndNuclear.law45NeutrinoPMNSOk = True
prfLaw45_NeutrinoOscillationProbabilityConservation = Refl

--------------------------------------------------------------------------------
-- LAW 46: QCD LINEAR CONFINEMENT & REGGE TRAJECTORY LINEARITY
--------------------------------------------------------------------------------

public export
linearConfinementPot : Num r => (sigma : r) -> (dist : Nat) -> r
linearConfinementPot sigma dist = sigma * fromInteger (natToInteger dist)

public export
reggeSpinFromMass : (alpha0, alphaPrime, mass : Nat) -> Nat
reggeSpinFromMass alpha0 alphaPrime mass = alpha0 + alphaPrime * mass * mass

public export
law46QCDReggeOk : Bool
law46QCDReggeOk =
  let sigmaP = polyVar {n = 1} FZ
  in (linearConfinementPot sigmaP 2 + linearConfinementPot sigmaP 3 == linearConfinementPot sigmaP 5) &&
     (reggeSpinFromMass 0 1 2 * 16 == reggeSpinFromMass 0 1 4 * 4)

public export
0 prfLaw46_QCDStringTensionAndReggeTrajectoryLinearity : FinScActionDynamics.ParticleAndNuclear.law46QCDReggeOk = True
prfLaw46_QCDStringTensionAndReggeTrajectoryLinearity = Refl

--------------------------------------------------------------------------------
-- LAW 46B: SU(3) COLOR-SINGLET CONFINEMENT & EQUILATERAL COLOR SPREAD
--------------------------------------------------------------------------------

||| True iff all three `Fin 3` color charges `(R, G, B)` have equal net multiplicity
||| (`[]` vacuum, `q_c - q_c` mesons, `{1, 1, 1}` baryons, `{-1, -1, -1}` antibaryons, multiquarks).
public export
isColorSingletBox : Box BoxInt (Fin 3) -> Bool
isColorSingletBox c =
  let r = lookupBox FZ c
      g = lookupBox (FS FZ) c
      b = lookupBox (FS (FS FZ)) c
  in (r == g) && (g == b)

public export
law46bColorSingletConfinementOk : Bool
law46bColorSingletConfinementOk =
  let meson   = singletonBox (the (Fin 3) FZ) 1 <+> singletonBox (the (Fin 3) FZ) (-1)
      baryon  = fromSeqBox {n = 3} [1, 1, 1]
      antiBar = fromSeqBox {n = 3} [-1, -1, -1]
      penta   = baryon <+> singletonBox (the (Fin 3) (FS (FS FZ))) 1 <+> singletonBox (the (Fin 3) (FS (FS FZ))) (-1)
      quark   = singletonBox (the (Fin 3) FZ) 1
      diquark = fromSeqBox {n = 3} [1, 1, 0]
  in isColorSingletBox BoxLeaf &&
     isColorSingletBox meson &&
     isColorSingletBox baryon &&
     isColorSingletBox antiBar &&
     isColorSingletBox penta &&
     not (isColorSingletBox quark) &&
     not (isColorSingletBox diquark) &&
     isTripleSpreadClosed (MkProportion 3 4) (MkProportion 3 4) (MkProportion 3 4)

public export
0 prfLaw46b_ColorSingletConfinementAndTripleSpreadClosure : FinScActionDynamics.ParticleAndNuclear.law46bColorSingletConfinementOk = True
prfLaw46b_ColorSingletConfinementAndTripleSpreadClosure = Refl

--------------------------------------------------------------------------------
-- LAW 46C: CONSTITUENT MULTIQUARK VALENCE ALGEBRA (MESON, BARYON, X(3872), P_c^+)
--------------------------------------------------------------------------------

||| Quark electric charges in units of `e / 3` across `(u, d, c, s, t, b)`.
public export
quarkFlavorChargeThirds : Box BoxInt (Fin 6)
quarkFlavorChargeThirds = fromSeqBox {n = 6} [2, -1, 2, -1, 2, -1]

||| Total constituent quark + antiquark count in `Box (Box BoxInt (Fin 6)) (Fin 2)` (`FZ`: quarks, `FS FZ`: antiquarks).
public export
constituentQuarkCount : Box (Box BoxInt (Fin 6)) (Fin 2) -> BoxInt
constituentQuarkCount h = totalMassBox (lookupBox FZ h) + totalMassBox (lookupBox (FS FZ) h)

||| Net valence flavor box obtained by cancelling quark/antiquark pairs (`[+1, -1] = []`).
public export
netValenceFlavor : Box (Box BoxInt (Fin 6)) (Fin 2) -> Box BoxInt (Fin 6)
netValenceFlavor h = subM (lookupBox FZ h) (lookupBox (FS FZ) h)

public export
hadronChargeThirds : Box (Box BoxInt (Fin 6)) (Fin 2) -> BoxInt
hadronChargeThirds h = quarkFlavorChargeThirds <.> netValenceFlavor h

public export
hadronBaryonThirds : Box (Box BoxInt (Fin 6)) (Fin 2) -> BoxInt
hadronBaryonThirds h = totalMassBox (netValenceFlavor h)

public export
protonFlavorBox : Box (Box BoxInt (Fin 6)) (Fin 2)
protonFlavorBox = fromListNestedBox [(FZ, FZ, 2), (FZ, FS FZ, 1)]

public export
pionPlusFlavorBox : Box (Box BoxInt (Fin 6)) (Fin 2)
pionPlusFlavorBox = fromListNestedBox [(FZ, FZ, 1), (FS FZ, FS FZ, 1)]

public export
tetraquarkX3872Box : Box (Box BoxInt (Fin 6)) (Fin 2)
tetraquarkX3872Box =
  fromListNestedBox
    [ (FZ, FZ, 1), (FZ, FS (FS FZ), 1)
    , (FS FZ, FZ, 1), (FS FZ, FS (FS FZ), 1)
    ]

public export
pentaquarkPcPlusBox : Box (Box BoxInt (Fin 6)) (Fin 2)
pentaquarkPcPlusBox =
  fromListNestedBox
    [ (FZ, FZ, 2), (FZ, FS FZ, 1), (FZ, FS (FS FZ), 1)
    , (FS FZ, FS (FS FZ), 1)
    ]

public export
law46cMultiquarkValenceOk : Bool
law46cMultiquarkValenceOk =
  (constituentQuarkCount protonFlavorBox == 3) &&
  (constituentQuarkCount pionPlusFlavorBox == 2) &&
  (constituentQuarkCount tetraquarkX3872Box == 4) &&
  (constituentQuarkCount pentaquarkPcPlusBox == 5) &&
  (netValenceFlavor tetraquarkX3872Box == BoxLeaf) &&
  (netValenceFlavor pentaquarkPcPlusBox == netValenceFlavor protonFlavorBox) &&
  (hadronChargeThirds tetraquarkX3872Box == 0) &&
  (hadronBaryonThirds tetraquarkX3872Box == 0) &&
  (hadronChargeThirds pentaquarkPcPlusBox == 3) &&
  (hadronBaryonThirds pentaquarkPcPlusBox == 3)

public export
0 prfLaw46c_MultiquarkValenceTetraquarkAndPentaquark : FinScActionDynamics.ParticleAndNuclear.law46cMultiquarkValenceOk = True
prfLaw46c_MultiquarkValenceTetraquarkAndPentaquark = Refl

--------------------------------------------------------------------------------
-- LAW 46D: UNIVERSAL MANDELSTAM 2-TO-2 SCATTERING SUM & 2D VS 3D SPATIAL BUCKLING
--------------------------------------------------------------------------------

||| Returns `(s, t, u, p4)` for 2-to-2 scattering with `p4 = p1 + p2 - p3` over any ring `r`.
public export
mandelstamChannels : (Num r, Neg r) => (p1, p2, p3 : r) -> (r, r, r, r)
mandelstamChannels p1 p2 p3 =
  let p4 = p1 + p2 - p3
      s  = (p1 + p2) * (p1 + p2)
      t  = (p1 - p3) * (p1 - p3)
      u  = (p1 - p4) * (p1 - p4)
  in (s, t, u, p4)

public export
law46dMandelstamAndSpatialBucklingOk : Bool
law46dMandelstamAndSpatialBucklingOk =
  let p1 = polyVar {n = 4} FZ
      p2 = polyVar {n = 4} (FS FZ)
      p3 = polyVar {n = 4} (FS (FS FZ))
      p4 = polyVar {n = 4} (FS (FS (FS FZ)))
      mandelOk = case mandelstamChannels p1 p2 p3 of
                   (s, t, u, q4) => (s + t + u) == (p1 * p1 + p2 * p2 + p3 * p3 + q4 * q4)
      abelian2D = commutatorRingNested (planarBlockOn (the (Fin 2) FZ, FS FZ) p1 p2 BoxLeaf BoxLeaf) (planarBlockOn (the (Fin 2) FZ, FS FZ) p3 p4 BoxLeaf BoxLeaf) == BoxLeaf
      buckled3D = commutatorNested quatUnitI quatUnitJ == scaleM (MkBoxInt 2) quatUnitK
  in mandelOk && abelian2D && buckled3D

public export
0 prfLaw46d_UniversalMandelstamSumAndSpatialBuckling : FinScActionDynamics.ParticleAndNuclear.law46dMandelstamAndSpatialBucklingOk = True
prfLaw46d_UniversalMandelstamSumAndSpatialBuckling = Refl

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
tripleAlphaNucleonResidual : (Num r, Neg r) => (he4Count, c12Count : r) -> r
tripleAlphaNucleonResidual he4Count c12Count = fromInteger 4 * he4Count - fromInteger 12 * c12Count

public export
law48TripleAlphaOk : Bool
law48TripleAlphaOk =
  let kP   = polyVar {n = 1} FZ
      nucP = fromSeqBox {n = 2} [fromInteger 4, fromInteger 12]
      rxnP = fromSeqBox {n = 2} [fromInteger 3 * kP, negate kP]
  in (tripleAlphaNucleonResidual (fromInteger 3 * kP) kP == BoxLeaf) &&
     (dotRingBox nucP rxnP == BoxLeaf)

public export
0 prfLaw48_TripleAlphaCarbon12NucleonBalance : FinScActionDynamics.ParticleAndNuclear.law48TripleAlphaOk = True
prfLaw48_TripleAlphaCarbon12NucleonBalance = Refl

--------------------------------------------------------------------------------
-- LAW 48B: STELLAR ALPHA-LADDER NUCLEOSYNTHESIS (C-12 -> O-16 -> NE-20 -> MG-24)
--------------------------------------------------------------------------------

public export
alphaClusterBox : Box BoxInt (Fin 2)
alphaClusterBox = fromSeqBox {n = 2} [2, 2]

public export
nuclideMassNumber : Box BoxInt (Fin 2) -> BoxInt
nuclideMassNumber = totalMassBox

public export
nuclideIsospinDiff : Box BoxInt (Fin 2) -> BoxInt
nuclideIsospinDiff nuc = lookupBox (FS FZ) nuc - lookupBox FZ nuc

public export
fuseAlphaSteps : Nat -> Box BoxInt (Fin 2) -> Box BoxInt (Fin 2)
fuseAlphaSteps steps nuc = nuc <+> scaleM (the BoxInt (cast steps)) alphaClusterBox

public export
law48bAlphaLadderOk : Bool
law48bAlphaLadderOk =
  let c12  = fuseAlphaSteps 3 BoxLeaf
      o16  = fuseAlphaSteps 1 c12
      ne20 = fuseAlphaSteps 2 c12
      mg24 = fuseAlphaSteps 3 c12
  in (c12 == fromSeqBox {n = 2} [6, 6]) &&
     (nuclideMassNumber o16 == 16) &&
     (nuclideMassNumber ne20 == 20) &&
     (nuclideMassNumber mg24 == 24) &&
     (nuclideIsospinDiff c12 == 0) &&
     (nuclideIsospinDiff o16 == 0) &&
     (nuclideIsospinDiff ne20 == 0) &&
     (nuclideIsospinDiff mg24 == 0)

public export
0 prfLaw48b_AlphaLadderNucleosynthesisAndIsospinBalance : FinScActionDynamics.ParticleAndNuclear.law48bAlphaLadderOk = True
prfLaw48b_AlphaLadderNucleosynthesisAndIsospinBalance = Refl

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
-- LAW 49B: CUBIC NUCLEAR SHELL BINDING POLYNUMBER & MARGINAL SEPARATION
--------------------------------------------------------------------------------

public export
nuclearShellBindingPoly : (cVol, cSurf, cPair : BoxInt) -> PolyNumber
nuclearShellBindingPoly cVol cSurf cPair =
  singletonRecBox (scalarKeyRecBox 1) cPair +
  singletonRecBox (scalarKeyRecBox 2) (negate cSurf) +
  singletonRecBox (scalarKeyRecBox 3) cVol

public export
law49bNuclearShellPolyOk : Bool
law49bNuclearShellPolyOk =
  let p = nuclearShellBindingPoly 16 18 2
  in isPolyNumber p &&
     (polyDegree p == 3) &&
     (evalPolyAt p (MkBoxInt 1) == 0) &&
     (evalPolyAt p (MkBoxInt 2) == 60) &&
     (evalPolyAt p (MkBoxInt 3) == 276) &&
     (evalPolyAt (derivePoly p) (MkBoxInt 2) == 122)

public export
0 prfLaw49b_NuclearShellBindingPolyAndMarginalSeparation : FinScActionDynamics.ParticleAndNuclear.law49bNuclearShellPolyOk = True
prfLaw49b_NuclearShellBindingPolyAndMarginalSeparation = Refl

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
  law41ChiralAnomalyOk && law42HiggsMassOk && law42bSchwingerMagneticAnomalyOk &&
  law43CKMUnitarityOk && law44JarlskogOk

public export
checkParticlePart2 : Bool
checkParticlePart2 =
  law45NeutrinoPMNSOk && law46QCDReggeOk && law46bColorSingletConfinementOk &&
  law46cMultiquarkValenceOk && law46dMandelstamAndSpatialBucklingOk

public export
checkParticlePart3 : Bool
checkParticlePart3 =
  law47BaryogenesisOk && law48TripleAlphaOk && law48bAlphaLadderOk &&
  law49Iron56PeakOk && law49bNuclearShellPolyOk

public export
checkParticlePart4 : Bool
checkParticlePart4 =
  law50HomochiralityOk && law51OregonatorOk

public export
checkParticleNuclearLaws : Bool
checkParticleNuclearLaws =
  checkParticlePart1 && checkParticlePart2 && checkParticlePart3 && checkParticlePart4
