module FinScActionDynamics.QuantumAndSpin

import FinScPhysics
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
  law23BornRuleOk && law24BohmianPotentialOk && law25TeleportationOk && law26JaynesCummingsOk

public export
checkQuantumSpinPart2 : Bool
checkQuantumSpinPart2 =
  law27BispinorBoostOk && law28GaugeSpinorShearOk && law29VacuumPolOk

public export
checkQuantumSpinLaws : Bool
checkQuantumSpinLaws = checkQuantumSpinPart1 && checkQuantumSpinPart2
