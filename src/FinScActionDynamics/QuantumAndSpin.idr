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
clonePairBox : (Ord k, ZeroGroup r, Num r) => Box r k -> Box r (k, k)
clonePairBox psi = pairRingBoxWith (,) psi psi

public export
noCloningCrossResidual : (Ord k, ZeroGroup r, Num r) => Box r k -> Box r k -> Box r (k, k)
noCloningCrossResidual a b = subBox (clonePairBox (a <+> b)) (clonePairBox a <+> clonePairBox b)

public export
law23cNoCloningObstructionOk : Bool
law23cNoCloningObstructionOk =
  let aP    = singletonBox (the (Fin 2) FZ) (polyVar {n = 2} FZ)
      bP    = singletonBox (the (Fin 2) (FS FZ)) (polyVar {n = 2} (FS FZ))
      e0    : Box BoxInt (Fin 2); e0 = fromSeqBox {n = 2} [1, 0]
      e1    : Box BoxInt (Fin 2); e1 = fromSeqBox {n = 2} [0, 1]
      obsOk = case measureSpinorQuadranceOnce (addM e0 e1) of
                MkPureObs out q _ => (out == addM e0 e1) && (q == MkBoxInt 2)
  in obsOk &&
     (noCloningCrossResidual aP bP == (pairRingBoxWith (,) aP bP <+> pairRingBoxWith (,) bP aP))

public export
0 prfLaw23c_NoCloningSuperpositionObstruction : FinScActionDynamics.QuantumAndSpin.law23cNoCloningObstructionOk = True
prfLaw23c_NoCloningSuperpositionObstruction = Refl

--------------------------------------------------------------------------------
-- LAW 23D: PAULI EXCLUSION ANTISYMMETRIC WEDGE & FERMI-DIRAC OCCUPATION
--------------------------------------------------------------------------------

||| Antisymmetric 2-fermion exterior/Slater state `a /\ b = a (x) b - b (x) a`
||| over any `(Ord k, ZeroGroup r, Num r)`. Identical single-particle states annihilate (`psi /\ psi == []`).
public export
fermionWedge : (Ord k, ZeroGroup r, Num r) => Box r k -> Box r k -> Box r (k, k)
fermionWedge a b = subBox (pairRingBoxWith (,) a b) (pairRingBoxWith (,) b a)

||| Exact rational single-mode Fermi-Dirac occupation `<n> = q / (1 + q)`
||| from the 2-state Pauli partition `PolyNumber` `Z_F(x) = 1 + x` (`n in {0, 1}`).
public export
fermiDiracOccupationProp : (fugacity : Proportion) -> Proportion
fermiDiracOccupationProp fugacity = levelWeightShare (1 + polyX) fugacity 1

public export
law23dPauliExclusionOk : Bool
law23dPauliExclusionOk =
  let a0       = polyVar {n = 4} FZ
      a1       = polyVar {n = 4} (FS FZ)
      b0       = polyVar {n = 4} (FS (FS FZ))
      b1       = polyVar {n = 4} (FS (FS (FS FZ)))
      psi1P    = fromSeqBox {n = 2} [a0, a1]
      psi2P    = fromSeqBox {n = 2} [b0, b1]
      slaterEq = fromListNestedBox [(FZ, FZ, a0), (FZ, FS FZ, a1), (FS FZ, FZ, a0), (FS FZ, FS FZ, a1)]
      slater12 = fromListNestedBox [(FZ, FZ, a0), (FZ, FS FZ, a1), (FS FZ, FZ, b0), (FS FZ, FS FZ, b1)]
  in (fermionWedge psi1P psi1P == BoxLeaf) &&
     (fermionWedge psi1P psi2P == negateBox (fermionWedge psi2P psi1P)) &&
     (lookupBox (FZ, FS FZ) (fermionWedge psi1P psi2P) == detOn (finSupportBox 2) slater12) &&
     (detOn (finSupportBox 2) slaterEq == BoxLeaf) &&
     (fermiDiracOccupationProp (MkProportion 0 1) == MkProportion 0 1) &&
     (fermiDiracOccupationProp (MkProportion 1 1) == MkProportion 1 2) &&
     (addProportion (levelWeightShare (1 + polyX) (MkProportion 3 5) 0)
                    (fermiDiracOccupationProp (MkProportion 3 5)) == MkProportion 1 1)

public export
0 prfLaw23d_PauliExclusionWedgeAndFermiDirac : FinScActionDynamics.QuantumAndSpin.law23dPauliExclusionOk = True
prfLaw23d_PauliExclusionWedgeAndFermiDirac = Refl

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
  let cP   = polyVar {n = 1} FZ
      st1P = singletonBox (the (Space 1) [-1]) (fromInteger 1) <+> singletonBox [1] (fromInteger 1)
      uniP = fromListBox [(the (Space 1) [-1], cP), ([0], cP), ([1], cP)]
      st1  = spaceUnitAxes {n = 1}
      peak = fromListBox [(the (Space 1) [-1], 1), ([0], 3), ([1], 1)]
  in (lookupBox (the (Space 1) [0]) (stencilRingLaplacian st1P uniP) == BoxLeaf) &&
     (bohmianPotentialAt st1 peak [0] == MkProportion 4 6)

public export
0 prfLaw24_BohmianPotentialVanishesOnUniformAmplitude : FinScActionDynamics.QuantumAndSpin.law24BohmianPotentialOk = True
prfLaw24_BohmianPotentialVanishesOnUniformAmplitude = Refl

--------------------------------------------------------------------------------
-- LAW 25: QUANTUM TELEPORTATION BELL-SYNDROME RESTORATION
--------------------------------------------------------------------------------

public export
bellCorrectionMatrix : (bZ, bX : Bool) -> Box (Box BoxInt (Fin 2)) (Fin 2)
bellCorrectionMatrix False False = twoKeyId FZ (FS FZ)
bellCorrectionMatrix False True  = twoKeySwap FZ (FS FZ)
bellCorrectionMatrix True  False = twoKeyDiag FZ (FS FZ)
bellCorrectionMatrix True  True  = composeNested (twoKeyDiag FZ (FS FZ)) (twoKeySwap FZ (FS FZ))

public export
reconstructTeleportedState : MultisetAlgebra BoxInt v => (bZ, bX : Bool) -> Box v (Fin 2) -> Box v (Fin 2)
reconstructTeleportedState bZ bX psi =
  let op = bellCorrectionMatrix bZ bX
  in actModuleNestedR (transposeNested op) (actModuleNestedR op psi)

public export
law25TeleportationOk : Bool
law25TeleportationOk =
  let psi = fromSeqBox {n = 2} [polyVar {n = 2} FZ, polyVar {n = 2} (FS FZ)]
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
-- LAW 26: JAYNES-CUMMINGS CAVITY QED & RABI SPLITTING QUADRANCE (`4 g^2 (n + 1)`)
--------------------------------------------------------------------------------

||| Square-root-free Bargmann-Fock `2 x 2` Jaynes-Cummings coupling block `[[0, g], [(n + 1) * g, 0]]`
||| (`a = d/dx`, `a^+ = x`), whose square is `(n + 1) * g^2 * I_2` and determinant is `-(n + 1) * g^2`.
public export
jaynesCummingsBlock : (ZeroGroup r, Num r) => (couplingG : r) -> (photons : Nat) -> Box (Box r (Fin 2)) (Fin 2)
jaynesCummingsBlock g n =
  fromListNestedBox
    [ (FZ, FS FZ, g)
    , (FS FZ, FZ, fromInteger (natToInteger (S n)) * g)
    ]

||| Exact quantum Rabi splitting quadrance `Omega_n^2 = 4 g^2 (n + 1)` (`Omega_n = 2 g sqrt(n + 1)`),
||| encoding `sqrt(n + 1)` quantization in pure polynomial/integer arithmetic without square roots.
public export
rabiSplittingQuadrance : Num r => (couplingG : r) -> (photons : Nat) -> r
rabiSplittingQuadrance g n = fromInteger 4 * g * g * fromInteger (natToInteger (S n))

||| On-resonance vacuum (`n = 0`) Jaynes-Cummings dressed doublet `(omega - g, omega + g)`.
public export
jaynesCummingsVacuumDoublet : (Num r, Neg r) => (omega, couplingG : r) -> (r, r)
jaynesCummingsVacuumDoublet omega g = (omega - g, omega + g)

public export
law26JaynesCummingsOk : Bool
law26JaynesCummingsOk =
  let omegaP            = polyVar {n = 2} FZ
      gP                = polyVar {n = 2} (FS FZ)
      (eMinus0, ePlus0) = jaynesCummingsVacuumDoublet omegaP gP
      jc2               = jaynesCummingsBlock gP 2
      gap0              = ePlus0 - eMinus0
  in (gap0 * gap0 == rabiSplittingQuadrance gP 0) &&
     (composeRingNested jc2 jc2 ==
        fromListNestedBox [(FZ, FZ, fromInteger 3 * gP * gP), (FS FZ, FS FZ, fromInteger 3 * gP * gP)]) &&
     (negate (fromInteger 4 * detOn (finSupportBox 2) jc2) == rabiSplittingQuadrance gP 2) &&
     (rabiSplittingQuadrance gP 3 == fromInteger 4 * rabiSplittingQuadrance gP 0)

public export
0 prfLaw26_JaynesCummingsVacuumRabiSplitting : FinScActionDynamics.QuantumAndSpin.law26JaynesCummingsOk = True
prfLaw26_JaynesCummingsVacuumRabiSplitting = Refl

--------------------------------------------------------------------------------
-- LAW 27: RELATIVISTIC BISPINOR DENSITY & PLANAR BOOST CHAIN COLLAPSE
--------------------------------------------------------------------------------

public export
bispinorDensity : (Ord k, ZeroGroup r, Num r) => Box r k -> r
bispinorDensity psi = dotRingBox psi psi

public export
collapsePlanarBoostChain : (ZeroGroup r, Num r, Neg r) => List (r, r) -> Box (Box r (Fin 2)) (Fin 2)
collapsePlanarBoostChain =
  foldl (\acc, (a, b) => composeRingNested acc (planarBlockOn (FZ, FS FZ) a zeroWeight b zeroWeight))
        (ringIdNestedOn (finSupportBox 2))

public export
law27BispinorBoostOk : Bool
law27BispinorBoostOk =
  let a1P  = polyVar {n = 4} FZ
      b1P  = polyVar {n = 4} (FS FZ)
      a2P  = polyVar {n = 4} (FS (FS FZ))
      b2P  = polyVar {n = 4} (FS (FS (FS FZ)))
      psiP = fromSeqBox {n = 4} [a1P, b1P, a2P, b2P]
      bMat = collapsePlanarBoostChain [(a1P, b1P), (a2P, b2P)]
  in (bispinorDensity psiP == (a1P * a1P + b1P * b1P + a2P * a2P + b2P * b2P)) &&
     (detOn (finSupportBox 2) bMat == (a1P * a1P - b1P * b1P) * (a2P * a2P - b2P * b2P))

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
gaugeCovariantStep : (Num r, Neg r) => (dPsi, charge, aMu, psi : r) -> r
gaugeCovariantStep dPsi charge aMu psi = dPsi - charge * aMu * psi

public export
spinorShearInteraction : (ZeroGroup r, Num r, Neg r) => (hPlus, hCross : r) -> Box r (Fin 2) -> r
spinorShearInteraction hPlus hCross currentJ =
  metricRingQuadrance (ttMetricShearBox hPlus hCross) currentJ

public export
law28GaugeSpinorShearOk : Bool
law28GaugeSpinorShearOk =
  let x0   = polyVar {n = 4} FZ
      x1   = polyVar {n = 4} (FS FZ)
      x2   = polyVar {n = 4} (FS (FS FZ))
      x3   = polyVar {n = 4} (FS (FS (FS FZ)))
      jVec = fromSeqBox {n = 2} [x2, x3]
  in (gaugeCovariantStep x0 x1 x2 x3 + x1 * x2 * x3 == x0) &&
     (gaugeCovariantStep x0 BoxLeaf x2 x3 == x0) &&
     (spinorShearInteraction x0 x1 jVec == (x0 * (x2 * x2 - x3 * x3) + fromInteger 2 * x1 * x2 * x3))

public export
0 prfLaw28_GaugeCovariantAndSpinorShearCoupling : FinScActionDynamics.QuantumAndSpin.law28GaugeSpinorShearOk = True
prfLaw28_GaugeCovariantAndSpinorShearCoupling = Refl

--------------------------------------------------------------------------------
-- LAW 29: 1-LOOP QED VACUUM POLARIZATION RUNNING COUPLING (`alpha_0 / (1 - alpha_0 Pi)`)
--------------------------------------------------------------------------------

||| Exact 1-loop Dyson-resummed QED running coupling `alpha(Q^2) = alpha_0 / (1 - alpha_0 * Pi(Q^2))`,
||| satisfying linear inverse-coupling running `alpha(Q^2)^{-1} = alpha_0^{-1} - Pi(Q^2)`.
public export
runningFineStructureProp : (alpha0, polLoop : Proportion) -> Proportion
runningFineStructureProp alpha0 polLoop =
  divProportion alpha0 (subProportion (MkProportion 1 1) (mulProportion alpha0 polLoop))

public export
law29VacuumPolOk : Bool
law29VacuumPolOk =
  let a0   = MkProportion 1 137
      piMZ = MkProportion 9 1
      aMZ  = runningFineStructureProp a0 piMZ
  in (runningFineStructureProp a0 (MkProportion 0 1) == a0) &&
     propGt aMZ a0 &&
     (aMZ == MkProportion 1 128) &&
     (subProportion (divProportion (MkProportion 1 1) a0)
                    (divProportion (MkProportion 1 1) aMZ) == piMZ)

public export
0 prfLaw29_VacuumPolarizationUVScreening : FinScActionDynamics.QuantumAndSpin.law29VacuumPolOk = True
prfLaw29_VacuumPolarizationUVScreening = Refl

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkQuantumSpinPart1 : Bool
checkQuantumSpinPart1 =
  law23BornRuleOk && law23bCoherenceAndTraceChannelOk &&
  law23cNoCloningObstructionOk && law23dPauliExclusionOk && law24BohmianPotentialOk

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
