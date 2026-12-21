module FinScActionDynamics.QuantumAndSpin

import FinScPhysics
import FinScActionDynamics.ActionMechanics
import FinScActionDynamics.ElectromagnetismAndWaves

%default total

--------------------------------------------------------------------------------
-- LAW 23: CONSTRUCTIVE BORN-RULE DENSITY PROJECTION
--------------------------------------------------------------------------------

public export
bornRuleProjection : (spec : RecBox BoxInt) -> (outcome : Nat) -> Proportion
bornRuleProjection spec = levelWeightShare spec (MkProportion 1 1)

public export
law23BornRuleOk : Bool
law23BornRuleOk =
  let spec = 2 + 3 * polyX + 5 * polyX * polyX
      pSum = addProportion (bornRuleProjection spec 0)
               (addProportion (bornRuleProjection spec 1) (bornRuleProjection spec 2))
  in (bornRuleProjection spec 0 == MkProportion 2 10) &&
     (bornRuleProjection spec 1 == MkProportion 3 10) &&
     (bornRuleProjection spec 2 == MkProportion 5 10) &&
     (pSum == MkProportion 1 1)

public export
0 prfLaw23_BornRuleRationalNormalization : FinScActionDynamics.QuantumAndSpin.law23BornRuleOk = True
prfLaw23_BornRuleRationalNormalization = Refl

--------------------------------------------------------------------------------
-- LAW 23B: ENSEMBLE PURITY, COHERENCE DEFICIT & TRACE-PRESERVING CHANNEL
--------------------------------------------------------------------------------

public export
law23bCoherenceAndTraceChannelOk : Bool
law23bCoherenceAndTraceChannelOk =
  let psi  : Box BoxInt (Fin 2); psi  = fromSeqBox {n = 2} [3, 4]
      e0   : Box BoxInt (Fin 2); e0   = fromSeqBox {n = 2} [1, 0]
      e1   : Box BoxInt (Fin 2); e1   = fromSeqBox {n = 2} [0, 1]
      dom2 : Box BoxInt (Fin 2); dom2 = tabulateFinBox {n = 2} (\_ => MkBoxInt 1)
      ch   : Box (Box BoxInt (Fin 2)) (Fin 2)
      ch   = fromListNestedBox [(FZ, FZ, MkBoxInt 3), (FZ, FS FZ, MkBoxInt 1), (FS FZ, FZ, MkBoxInt 1), (FS FZ, FS FZ, MkBoxInt 3)]
      pop  : Box BoxInt (Fin 2); pop  = fromSeqBox {n = 2} [5, 7]
  in (ensembleCoherenceDeficit [psi] == MkBoxInt 0) &&
     (ensembleCoherenceShare [psi] == MkProportion 1 1) &&
     (ensembleCoherenceDeficit [e0, e1] == MkBoxInt 4) &&
     (ensembleCoherenceShare [e0, e1] == MkProportion 0 1) &&
     isMagicBoxOn dom2 4 ch &&
     (totalMassBox (actNestedR ch pop) == 4 * totalMassBox pop)

public export
0 prfLaw23b_PureVsMixedCoherenceAndTraceChannel : FinScActionDynamics.QuantumAndSpin.law23bCoherenceAndTraceChannelOk = True
prfLaw23b_PureVsMixedCoherenceAndTraceChannel = Refl

--------------------------------------------------------------------------------
-- LAW 23C: QTT 1 SINGLE-COPY READOUT & ALGEBRAIC NO-CLONING OBSTRUCTION
--------------------------------------------------------------------------------

public export
measureSpinorQuadranceOnce : (psi : Box BoxInt (Fin 2)) -> PureObservation psi BoxInt
measureSpinorQuadranceOnce psi = MkPureObs psi (psi <.> psi) Refl

public export
clonePairBox : Ord k => Box BoxInt k -> Box BoxInt (k, k)
clonePairBox psi = pairBoxWith (,) psi psi

public export
noCloningCrossResidual : Ord k => Box BoxInt k -> Box BoxInt k -> Box BoxInt (k, k)
noCloningCrossResidual a b = subM (clonePairBox (addM a b)) (addM (clonePairBox a) (clonePairBox b))

public export
law23cNoCloningObstructionOk : Bool
law23cNoCloningObstructionOk =
  let e0 : Box BoxInt (Fin 2); e0 = fromSeqBox {n = 2} [1, 0]
      e1 : Box BoxInt (Fin 2); e1 = fromSeqBox {n = 2} [0, 1]
      obsOk = case measureSpinorQuadranceOnce (addM e0 e1) of
                MkPureObs out q _ => (out == addM e0 e1) && (q == MkBoxInt 2)
  in obsOk && (boxNonZeroCount (noCloningCrossResidual e0 e1) == 2)

public export
0 prfLaw23c_NoCloningSuperpositionObstruction : FinScActionDynamics.QuantumAndSpin.law23cNoCloningObstructionOk = True
prfLaw23c_NoCloningSuperpositionObstruction = Refl

--------------------------------------------------------------------------------
-- LAW 24: BOHMIAN QUANTUM POTENTIAL (`Q = - Laplacian(R) / (2 R)`)
--------------------------------------------------------------------------------

public export
bohmianPotentialAt : MonoidCoord k => (stencil, amp : Box BoxInt k) -> k -> Proportion
bohmianPotentialAt stencil amp pos =
  let lapR = lookupBox pos (stencilLaplacian stencil amp)
      rVal = lookupBox pos amp
  in safeAffineProp (negate lapR) (2 * rVal)

public export
law24BohmianPotentialOk : Bool
law24BohmianPotentialOk =
  let st1  = (spaceBasis {n = 1}).unitAxes
      uni  = fromListBox [(the (Space 1) [-1], 3), ([0], 3), ([1], 3)]
      peak = fromListBox [(the (Space 1) [-1], 1), ([0], 3), ([1], 1)]
  in (bohmianPotentialAt st1 uni [0] == MkProportion 0 1) &&
     (bohmianPotentialAt st1 peak [0] == MkProportion 4 6)

public export
0 prfLaw24_BohmianPotentialVanishesOnUniformAmplitude : FinScActionDynamics.QuantumAndSpin.law24BohmianPotentialOk = True
prfLaw24_BohmianPotentialVanishesOnUniformAmplitude = Refl

--------------------------------------------------------------------------------
-- LAW 25: QUANTUM TELEPORTATION BELL-SYNDROME RESTORATION
--------------------------------------------------------------------------------

public export
bellCorrectionMatrix : (bZ, bX : Bool) -> Box (Box BoxInt (Fin 2)) (Fin 2)
bellCorrectionMatrix False False = dihedron 1 0 0 0
bellCorrectionMatrix False True  = twoKeySwap FZ (FS FZ)
bellCorrectionMatrix True  False = twoKeyDiag FZ (FS FZ)
bellCorrectionMatrix True  True  = composeNested (twoKeyDiag FZ (FS FZ)) (twoKeySwap FZ (FS FZ))

public export
reconstructTeleportedState : (bZ, bX : Bool) -> Box BoxInt (Fin 2) -> Box BoxInt (Fin 2)
reconstructTeleportedState bZ bX psi =
  let op = bellCorrectionMatrix bZ bX
  in actNestedR (transposeNested op) (actNestedR op psi)

public export
law25TeleportationOk : Bool
law25TeleportationOk =
  let psi = fromSeqBox {n = 2} [3, 5]
  in (reconstructTeleportedState False False psi == psi) &&
     (reconstructTeleportedState False True  psi == psi) &&
     (reconstructTeleportedState True  False psi == psi) &&
     (reconstructTeleportedState True  True  psi == psi)

public export
0 prfLaw25_QuantumTeleportationAllFourSyndromes : FinScActionDynamics.QuantumAndSpin.law25TeleportationOk = True
prfLaw25_QuantumTeleportationAllFourSyndromes = Refl

--------------------------------------------------------------------------------
-- LAW 25B: HADAMARD INVOLUTION (H^2 = 2 I_2), CNOT & BELL ENTANGLEMENT
--------------------------------------------------------------------------------

public export
hadamardBox2 : Box (Box BoxInt (Fin 2)) (Fin 2)
hadamardBox2 = twoKeySwap FZ (FS FZ) <+> twoKeyDiag FZ (FS FZ)

public export
cnotBox4 : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
cnotBox4 =
  let k00 : (Fin 2, Fin 2); k00 = (FZ, FZ)
      k01 : (Fin 2, Fin 2); k01 = (FZ, FS FZ)
      k10 : (Fin 2, Fin 2); k10 = (FS FZ, FZ)
      k11 : (Fin 2, Fin 2); k11 = (FS FZ, FS FZ)
  in fromListNestedBox [(k00, k00, MkBoxInt 1), (k01, k01, MkBoxInt 1), (k10, k11, MkBoxInt 1), (k11, k10, MkBoxInt 1)]

public export
bellPhiPlusBox : Box BoxInt (Fin 2, Fin 2)
bellPhiPlusBox =
  let hOnFirst = kroneckerNested hadamardBox2 (twoKeyId FZ (FS FZ))
      ket00    = singletonBox (the (Fin 2) FZ, the (Fin 2) FZ) (MkBoxInt 1)
  in actNestedR cnotBox4 (actNestedR hOnFirst ket00)

public export
law25bHadamardBellEntanglementOk : Bool
law25bHadamardBellEntanglementOk =
  (composeNested hadamardBox2 hadamardBox2 == scaleM (MkBoxInt 2) (twoKeyId FZ (FS FZ))) &&
  (composeNested cnotBox4 cnotBox4 == coupledTwoKeyId (,) FZ (FS FZ)) &&
  (bellPhiPlusBox == fromListBox [((FZ, FZ), MkBoxInt 1), ((FS FZ, FS FZ), MkBoxInt 1)]) &&
  (safeAffineProp (sq (lookupBox (FZ, FZ) bellPhiPlusBox)) (bellPhiPlusBox <.> bellPhiPlusBox) == MkProportion 1 2)

public export
0 prfLaw25b_HadamardInvolutionAndBellStateCreation : FinScActionDynamics.QuantumAndSpin.law25bHadamardBellEntanglementOk = True
prfLaw25b_HadamardInvolutionAndBellStateCreation = Refl

--------------------------------------------------------------------------------
-- LAW 25C: CLIFFORD CONJUGATION (H X H = 2 Z, H Z H = 2 X) & BELL STABILIZERS
--------------------------------------------------------------------------------

public export
law25cCliffordStabilizerOk : Bool
law25cCliffordStabilizerOk =
  let xGate = twoKeySwap FZ (FS FZ)
      zGate = twoKeyDiag FZ (FS FZ)
      xx    = kroneckerNested xGate xGate
      zz    = kroneckerNested zGate zGate
  in (composeNested hadamardBox2 (composeNested xGate hadamardBox2) == scaleM (MkBoxInt 2) zGate) &&
     (composeNested hadamardBox2 (composeNested zGate hadamardBox2) == scaleM (MkBoxInt 2) xGate) &&
     (commutatorNested xx zz == BoxLeaf) &&
     (actNestedR xx bellPhiPlusBox == bellPhiPlusBox) &&
     (actNestedR zz bellPhiPlusBox == bellPhiPlusBox)

public export
0 prfLaw25c_CliffordGateConjugationAndBellStabilizers : FinScActionDynamics.QuantumAndSpin.law25cCliffordStabilizerOk = True
prfLaw25c_CliffordGateConjugationAndBellStabilizers = Refl

--------------------------------------------------------------------------------
-- LAW 25D: 2-QUBIT HADAMARD-INTERFERENCE DEUTSCH-JOZSA ORACLE CLASSIFICATION
--------------------------------------------------------------------------------

public export
phaseOracleDiag : ((Fin 2, Fin 2) -> Bool) -> Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
phaseOracleDiag f =
  let sgn : (Fin 2, Fin 2) -> BoxInt
      sgn k = if f k then MkBoxInt (-1) else MkBoxInt 1
      k00 : (Fin 2, Fin 2); k00 = (FZ, FZ)
      k01 : (Fin 2, Fin 2); k01 = (FZ, FS FZ)
      k10 : (Fin 2, Fin 2); k10 = (FS FZ, FZ)
      k11 : (Fin 2, Fin 2); k11 = (FS FZ, FS FZ)
  in diagEmbedNested (fromListBox [(k00, sgn k00), (k01, sgn k01), (k10, sgn k10), (k11, sgn k11)])

public export
deutschJozsaInterference : ((Fin 2, Fin 2) -> Bool) -> Box BoxInt (Fin 2, Fin 2)
deutschJozsaInterference f =
  let h2    = kroneckerNested hadamardBox2 hadamardBox2
      ket00 = singletonBox (the (Fin 2) FZ, the (Fin 2) FZ) (MkBoxInt 1)
  in actNestedR h2 (actNestedR (phaseOracleDiag f) (actNestedR h2 ket00))

public export
law25dDeutschJozsaInterferenceOk : Bool
law25dDeutschJozsaInterferenceOk =
  (deutschJozsaInterference (\_ => False) == singletonBox (the (Fin 2) FZ, the (Fin 2) FZ) (MkBoxInt 4)) &&
  (deutschJozsaInterference (\_ => True) == singletonBox (the (Fin 2) FZ, the (Fin 2) FZ) (MkBoxInt (-4))) &&
  (lookupBox (the (Fin 2) FZ, the (Fin 2) FZ) (deutschJozsaInterference (\(b1, _) => b1 == FS FZ)) == MkBoxInt 0) &&
  (lookupBox (the (Fin 2) FZ, the (Fin 2) FZ) (deutschJozsaInterference (\(b1, b2) => b1 /= b2)) == MkBoxInt 0)

public export
0 prfLaw25d_DeutschJozsaHadamardInterference : FinScActionDynamics.QuantumAndSpin.law25dDeutschJozsaInterferenceOk = True
prfLaw25d_DeutschJozsaHadamardInterference = Refl

--------------------------------------------------------------------------------
-- LAW 26: JAYNES-CUMMINGS CAVITY QED & VACUUM RABI SPLITTING
--------------------------------------------------------------------------------

public export
rabiSplitting : (couplingG : BoxInt) -> (photons : Nat) -> BoxInt
rabiSplitting g n = 2 * g * (cast n + 1)

public export
jaynesCummingsDoublet : (omega, couplingG : BoxInt) -> (photons : Nat) -> (BoxInt, BoxInt)
jaynesCummingsDoublet omega g n =
  let mid  = cast n * omega
      half = g * (cast n + 1)
  in (mid - half, mid + half)

public export
law26JaynesCummingsOk : Bool
law26JaynesCummingsOk =
  let (eMinus, ePlus) = jaynesCummingsDoublet 10 3 0
  in (rabiSplitting 3 0 == 6) &&
     (ePlus - eMinus == 6) &&
     (rabiSplitting 3 2 == 18)

public export
0 prfLaw26_JaynesCummingsVacuumRabiSplitting : FinScActionDynamics.QuantumAndSpin.law26JaynesCummingsOk = True
prfLaw26_JaynesCummingsVacuumRabiSplitting = Refl

--------------------------------------------------------------------------------
-- LAW 27: RELATIVISTIC BISPINOR DENSITY & DIHEDRON BOOST CHAIN COLLAPSE
--------------------------------------------------------------------------------

public export
bispinorDensity : Ord k => Box BoxInt k -> BoxInt
bispinorDensity psi = psi <.> psi

public export
collapseDihedronBoostChain : List (BoxInt, BoxInt) -> Box (Box BoxInt (Fin 2)) (Fin 2)
collapseDihedronBoostChain = foldl (\acc, (a, b) => composeNested acc (dihedron a 0 b 0)) (dihedron 1 0 0 0)

public export
law27BispinorBoostOk : Bool
law27BispinorBoostOk =
  let psi  = fromSeqBox {n = 4} [1, -2, 3, -4]
      bMat = collapseDihedronBoostChain [(5, 3), (13, 12)]
  in (bispinorDensity psi == 30) &&
     (detOn (finSupportBox 2) bMat == (5 * 5 - 3 * 3) * (13 * 13 - 12 * 12))

public export
0 prfLaw27_BispinorPositiveDensityAndBoostChainDeterminant : FinScActionDynamics.QuantumAndSpin.law27BispinorBoostOk = True
prfLaw27_BispinorPositiveDensityAndBoostChainDeterminant = Refl

--------------------------------------------------------------------------------
-- LAW 27B: CHIRAL GRADE-5 PROJECTORS & UNIVERSAL WEYL SPREAD PERSISTENCE
--------------------------------------------------------------------------------

public export
chiralProjLeft, chiralProjRight : Box (Box BoxInt (Fin 2, Fin 2)) (Fin 2, Fin 2)
chiralProjLeft  = subM spinorId4 gradeFlip5
chiralProjRight = addM spinorId4 gradeFlip5

public export
law27bChiralProjectorsAndWeylBoostOk : Bool
law27bChiralProjectorsAndWeylBoostOk =
  let x = polyVar {n = 3} FZ
      y = polyVar {n = 3} (FS FZ)
      u = polyVar {n = 3} (FS (FS FZ))
      m = companionSpreadMatrix x y
  in (addM chiralProjLeft chiralProjRight == scaleM (MkBoxInt 2) spinorId4) &&
     (composeNested chiralProjLeft chiralProjRight == BoxLeaf) &&
     (composeNested chiralProjLeft chiralProjLeft == scaleM (MkBoxInt 2) chiralProjLeft) &&
     (lookupNestedBox FZ FZ m * u == fromInteger 2 * (x * x - y * y) * u) &&
     (lookupNestedBox (FS FZ) FZ m * u == (x * x + y * y) * u)

public export
0 prfLaw27b_ChiralProjectorsAndUniversalWeylSpreadBoost : FinScActionDynamics.QuantumAndSpin.law27bChiralProjectorsAndWeylBoostOk = True
prfLaw27b_ChiralProjectorsAndUniversalWeylSpreadBoost = Refl

--------------------------------------------------------------------------------
-- LAW 28: GAUGE-COVARIANT STEP & METRIC-SHEAR SPINOR COUPLING
--------------------------------------------------------------------------------

public export
gaugeCovariantStep : (dPsi, charge, aMu, psi : BoxInt) -> BoxInt
gaugeCovariantStep dPsi charge aMu psi = dPsi - charge * aMu * psi

public export
spinorShearInteraction : (hPlus, hCross : BoxInt) -> Box BoxInt (Fin 2) -> BoxInt
spinorShearInteraction hPlus hCross currentJ =
  metricQuadrance (ttMetricShearBox hPlus hCross) currentJ

public export
law28GaugeSpinorShearOk : Bool
law28GaugeSpinorShearOk =
  let jVec = fromSeqBox {n = 2} [3, 1]
  in (gaugeCovariantStep 10 2 3 1 == 4) &&
     (spinorShearInteraction 2 5 jVec == 46)

public export
0 prfLaw28_GaugeCovariantAndSpinorShearCoupling : FinScActionDynamics.QuantumAndSpin.law28GaugeSpinorShearOk = True
prfLaw28_GaugeCovariantAndSpinorShearCoupling = Refl

--------------------------------------------------------------------------------
-- LAW 29: VACUUM POLARIZATION UV RUNNING COUPLING
--------------------------------------------------------------------------------

public export
runningFineStructureProp : (alpha0, qSq : Proportion) -> (loopCutoff : Nat) -> Proportion
runningFineStructureProp alpha0 qSq cutoff =
  let loopFactor = MkProportion 1 (3 * (1 + cast cutoff))
  in addProportion alpha0 (mulProportion alpha0 (mulProportion qSq loopFactor))

public export
law29VacuumPolOk : Bool
law29VacuumPolOk =
  let a0  = MkProportion 1 137
      aHi = runningFineStructureProp a0 (MkProportion 6 1) 1
  in propGt aHi a0 &&
     (aHi == MkProportion 2 137)

public export
0 prfLaw29_VacuumPolarizationUVScreening : FinScActionDynamics.QuantumAndSpin.law29VacuumPolOk = True
prfLaw29_VacuumPolarizationUVScreening = Refl

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkQuantumSpinPart1 : Bool
checkQuantumSpinPart1 =
  law23BornRuleOk && law23bCoherenceAndTraceChannelOk && law23cNoCloningObstructionOk && law24BohmianPotentialOk

public export
checkQuantumSpinPart2 : Bool
checkQuantumSpinPart2 =
  law25TeleportationOk && law25bHadamardBellEntanglementOk && law25cCliffordStabilizerOk && law25dDeutschJozsaInterferenceOk

public export
checkQuantumSpinPart3 : Bool
checkQuantumSpinPart3 =
  law26JaynesCummingsOk && law27BispinorBoostOk && law27bChiralProjectorsAndWeylBoostOk

public export
checkQuantumSpinPart4 : Bool
checkQuantumSpinPart4 =
  law28GaugeSpinorShearOk && law29VacuumPolOk

public export
checkQuantumSpinLaws : Bool
checkQuantumSpinLaws =
  checkQuantumSpinPart1 && checkQuantumSpinPart2 && checkQuantumSpinPart3 && checkQuantumSpinPart4
