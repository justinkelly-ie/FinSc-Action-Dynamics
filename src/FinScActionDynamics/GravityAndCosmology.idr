module FinScActionDynamics.GravityAndCosmology

import FinScPhysics
import FinScActionDynamics.EmpiricalCatalog

%default total

--------------------------------------------------------------------------------
-- LAW 52: CHANDRASEKHAR & TOLMAN-OPPENHEIMER-VOLKOFF COLLAPSE LIMITS
--------------------------------------------------------------------------------

public export
degeneracySupportMargin : (degenK, gravG, mass : BoxInt) -> BoxInt
degeneracySupportMargin degenK gravG mass = degenK - gravG * mass

||| Compact star regime parameterized by electron degeneracy threshold, neutron degeneracy threshold,
||| and gravitational coupling: `0 = WhiteDwarf`, `1 = NeutronStar`, `2 = BlackHole`.
public export
compactStarRegime : (kElec, kNeut, gravG, mass : BoxInt) -> Nat
compactStarRegime kElec kNeut gravG mass =
  if degeneracySupportMargin kElec gravG mass >= 0 then 0
  else if degeneracySupportMargin kNeut gravG mass >= 0 then 1
  else 2

public export
law52CollapseHierarchyOk : Bool
law52CollapseHierarchyOk =
  (compactStarRegime 84 108 1 60 == 0) &&
  (compactStarRegime 84 108 1 96 == 1) &&
  (compactStarRegime 84 108 1 120 == 2) &&
  (compactStarRegime 10 20 2 4 == 0) &&
  (compactStarRegime 10 20 2 8 == 1) &&
  (compactStarRegime 10 20 2 12 == 2)

public export
0 prfLaw52_ChandrasekharAndTOVCollapseHierarchy : FinScActionDynamics.GravityAndCosmology.law52CollapseHierarchyOk = True
prfLaw52_ChandrasekharAndTOVCollapseHierarchy = Refl

--------------------------------------------------------------------------------
-- LAW 53: KERR ROTATING ERGOSPHERE & PENROSE ENERGY EXTRACTION
--------------------------------------------------------------------------------

public export
kerrSubExtremalMargin : (Num r, Neg r) => (mass, spinA : r) -> r
kerrSubExtremalMargin mass spinA = mass * mass - spinA * spinA

public export
kerrErgosphereRadius : Num r => (mass : r) -> r
kerrErgosphereRadius mass = fromInteger 2 * mass

public export
penroseExtractedEnergy : Neg r => (eInitial, eCaptured : r) -> r
penroseExtractedEnergy eInitial eCaptured = (eInitial - eCaptured) - eInitial

public export
law53KerrPenroseOk : Bool
law53KerrPenroseOk =
  let mP = polyVar {n = 2} FZ
      aP = polyVar {n = 2} (FS FZ)
  in (kerrSubExtremalMargin mP aP == (mP - aP) * (mP + aP)) &&
     (kerrErgosphereRadius mP == mP + mP) &&
     (penroseExtractedEnergy mP (negate aP) == aP)

public export
0 prfLaw53_KerrErgosphereAndPenroseExtraction : FinScActionDynamics.GravityAndCosmology.law53KerrPenroseOk = True
prfLaw53_KerrErgosphereAndPenroseExtraction = Refl

--------------------------------------------------------------------------------
-- LAW 54: HAWKING-PAGE ADS THERMAL-TO-BLACK-HOLE PHASE TRANSITION
--------------------------------------------------------------------------------

public export
hawkingPageFreeEnergyDiff : (Num r, Neg r) => (critT, scale, temp : r) -> r
hawkingPageFreeEnergyDiff critT scale temp = (critT - temp) * scale

public export
isBlackHolePhaseDominant : (critT, scale, temp : BoxInt) -> Bool
isBlackHolePhaseDominant critT scale temp = hawkingPageFreeEnergyDiff critT scale temp < 0

public export
law54HawkingPageOk : Bool
law54HawkingPageOk =
  let tcP = polyVar {n = 3} FZ
      dTP = polyVar {n = 3} (FS FZ)
      scP = polyVar {n = 3} (FS (FS FZ))
  in (hawkingPageFreeEnergyDiff tcP scP (tcP - dTP) + hawkingPageFreeEnergyDiff tcP scP (tcP + dTP) == BoxLeaf) &&
     not (isBlackHolePhaseDominant 50 10 30) &&
     isBlackHolePhaseDominant 50 10 70

public export
0 prfLaw54_HawkingPageThermalToBlackHoleCrossover : FinScActionDynamics.GravityAndCosmology.law54HawkingPageOk = True
prfLaw54_HawkingPageThermalToBlackHoleCrossover = Refl

--------------------------------------------------------------------------------
-- LAW 55: HAWKING HORIZON RADIATION & EVAPORATION CONSERVATION
--------------------------------------------------------------------------------

public export
hawkingTemperatureProp : (horizonArea : Nat) -> Proportion
hawkingTemperatureProp area =
  let aSafe : BoxInt
      aSafe = if area == 0 then 1 else cast area
  in safeAffineProp 1 (2 * aSafe)

public export
stepHorizonEvaporation : (BoxInt, BoxInt) -> (BoxInt, BoxInt)
stepHorizonEvaporation (bhMass, radE) =
  if bhMass > 0 then (bhMass - 1, radE + 1) else (0, radE)

public export
law55HawkingEvapOk : Bool
law55HawkingEvapOk =
  case iterateN 4 stepHorizonEvaporation (10, 0) of
    (m1, r1) =>
      (hawkingTemperatureProp 54 == MkProportion 1 108) &&
      (m1 == 6) && (r1 == 4) && (m1 + r1 == 10)

public export
0 prfLaw55_HawkingEvaporationMassRadiationConservation : FinScActionDynamics.GravityAndCosmology.law55HawkingEvapOk = True
prfLaw55_HawkingEvaporationMassRadiationConservation = Refl

--------------------------------------------------------------------------------
-- LAW 56: UNITARY PAGE ENTROPY CURVE
--------------------------------------------------------------------------------

public export
discretePageEntropy : (t, totalBudget : Nat) -> Nat
discretePageEntropy t totalBudget = min t (minus totalBudget t)

public export
pageTurnoverTime : Nat -> Nat
pageTurnoverTime = half

public export
law56PageCurveOk : Bool
law56PageCurveOk =
  (discretePageEntropy 0 12 == 0) &&
  (discretePageEntropy 12 12 == 0) &&
  (discretePageEntropy (pageTurnoverTime 12) 12 == 6) &&
  (discretePageEntropy 4 12 == discretePageEntropy 8 12)

public export
0 prfLaw56_UnitaryPageCurveEndpointsAndSymmetry : FinScActionDynamics.GravityAndCosmology.law56PageCurveOk = True
prfLaw56_UnitaryPageCurveEndpointsAndSymmetry = Refl

--------------------------------------------------------------------------------
-- LAW 57: BEKENSTEIN-HAWKING HOLOGRAPHIC BOUNDARY SATURATION
--------------------------------------------------------------------------------

public export
cubicBoundaryArea : (dimL : Nat) -> Nat
cubicBoundaryArea l = 6 * l * l

public export
saturateHolographicBulk : (dimL, bulkTokens : Nat) -> (Nat, Nat)
saturateHolographicBulk dimL bulk =
  let cap = cubicBoundaryArea dimL
  in if bulk <= cap then (bulk, 0) else (cap, minus bulk cap)

public export
law57HolographicBoundOk : Bool
law57HolographicBoundOk =
  (cubicBoundaryArea 3 == 54) &&
  (saturateHolographicBulk 3 40 == (40, 0)) &&
  (saturateHolographicBulk 3 70 == (54, 16))

public export
0 prfLaw57_BekensteinHawkingHolographicSaturation : FinScActionDynamics.GravityAndCosmology.law57HolographicBoundOk = True
prfLaw57_BekensteinHawkingHolographicSaturation = Refl

--------------------------------------------------------------------------------
-- LAW 57B: RELATIVISTIC (3+1)D FLUID STRESS-ENERGY TRACE (RADIATION VS VACUUM)
--------------------------------------------------------------------------------

public export
isotropicFluidStress4D : ZeroGroup r => (rho, pressure : r) -> Box (Box r (Fin 4)) (Fin 4)
isotropicFluidStress4D rho pressure =
  diagEmbedNested (fromSeqBox {n = 4} [rho, pressure, pressure, pressure])

public export
stressEnergyTrace4D : MultisetAlgebra BoxInt r => Box (Box r (Fin 4)) (Fin 4) -> r
stressEnergyTrace4D tMat = traceNested (composeNested (redMetric {n = 4}) tMat)

public export
law57bFluidStressTraceOk : Bool
law57bFluidStressTraceOk =
  let rhoP = polyVar {n = 2} FZ
      pP   = polyVar {n = 2} (FS FZ)
  in (stressEnergyTrace4D (isotropicFluidStress4D rhoP pP) == (rhoP - fromInteger 3 * pP)) &&
     (stressEnergyTrace4D (isotropicFluidStress4D (fromInteger 3 * pP) pP) == BoxLeaf) &&
     (stressEnergyTrace4D (isotropicFluidStress4D rhoP BoxLeaf) == rhoP) &&
     (stressEnergyTrace4D (isotropicFluidStress4D rhoP (negate rhoP)) == fromInteger 4 * rhoP)

public export
0 prfLaw57b_RelativisticFluidStressAndRadiationTraceZero : FinScActionDynamics.GravityAndCosmology.law57bFluidStressTraceOk = True
prfLaw57b_RelativisticFluidStressAndRadiationTraceZero = Refl

--------------------------------------------------------------------------------
-- LAW 58: RYU-TAKAYANAGI MINIMAL BOUNDARY ENTANGLEMENT AREA
--------------------------------------------------------------------------------

public export
minimalBoundaryCut : (subLen, totalLen : Nat) -> Nat
minimalBoundaryCut subLen totalLen = min subLen (minus totalLen subLen)

public export
law58RyuTakayanagiOk : Bool
law58RyuTakayanagiOk =
  (minimalBoundaryCut 3 10 == minimalBoundaryCut 7 10) &&
  (minimalBoundaryCut 3 10 == 3) &&
  (minimalBoundaryCut 8 10 <= minimalBoundaryCut 4 10 + minimalBoundaryCut 4 10)

public export
0 prfLaw58_RyuTakayanagiComplementarityAndSubadditivity : FinScActionDynamics.GravityAndCosmology.law58RyuTakayanagiOk = True
prfLaw58_RyuTakayanagiComplementarityAndSubadditivity = Refl

--------------------------------------------------------------------------------
-- LAW 58B: SPIN-EDGE TRIAD ADMISSIBILITY & AREA-PRESERVING REWIRING
--------------------------------------------------------------------------------

public export
isAdmissibleSpinTriad : (twoJ1, twoJ2, twoJ3 : Nat) -> Bool
isAdmissibleSpinTriad a b c =
  isEvenNat (a + b + c) && (a <= b + c) && (b <= a + c) && (c <= a + b)

public export
rewireSpinEdgeWeights : MultisetAlgebra BoxInt v => Box (Box BoxInt (Fin 3)) (Fin 3) -> Box v (Fin 3) -> Box v (Fin 3)
rewireSpinEdgeWeights = actModuleNestedR

public export
law58bSpinTriadAndAreaOk : Bool
law58bSpinTriadAndAreaOk =
  let dom    : Box BoxInt (Fin 3)
      dom    = tabulateFinBox (\_ => 1)
      w      : Box (Box BoxInt (Fin 3)) (Fin 3)
      w      = fromListNestedBox
                 [ (FZ, FZ, 1), (FZ, FS FZ, 2)
                 , (FS FZ, FS FZ, 1), (FS FZ, FS (FS FZ), 2)
                 , (FS (FS FZ), FZ, 2), (FS (FS FZ), FS (FS FZ), 1)
                 ]
      spinsP = fromSeqBox {n = 3} [polyVar {n = 3} FZ, polyVar {n = 3} (FS FZ), polyVar {n = 3} (FS (FS FZ))]
  in isAdmissibleSpinTriad 1 1 2 &&
     isAdmissibleSpinTriad 2 2 2 &&
     not (isAdmissibleSpinTriad 1 1 1) &&
     not (isAdmissibleSpinTriad 1 1 4) &&
     isMagicBoxOn dom 3 w &&
     (totalMassBox (rewireSpinEdgeWeights w spinsP) == fromInteger 3 * totalMassBox spinsP)

public export
0 prfLaw58b_SpinTriadAdmissibilityAndAreaRewiringConservation : FinScActionDynamics.GravityAndCosmology.law58bSpinTriadAndAreaOk = True
prfLaw58b_SpinTriadAdmissibilityAndAreaRewiringConservation = Refl

--------------------------------------------------------------------------------
-- LAW 59: DEWITT SUPERMETRIC & WHEELER-DEWITT ZERO CONSTRAINT
--------------------------------------------------------------------------------

public export
scaledDeWittSupermetric : (Num r, Neg r) => (gAc, gBd, gAd, gBc, gAb, gCd : r) -> r
scaledDeWittSupermetric gAc gBd gAd gBc gAb gCd =
  (gAc * gBd + gAd * gBc) - fromInteger 2 * (gAb * gCd)

public export
wheelerDeWittConstraint : (Num r, Neg r) => (eGrav, eMatter, eRef : r) -> r
wheelerDeWittConstraint eGrav eMatter eRef = eGrav + eMatter - eRef

public export
law59WheelerDeWittOk : Bool
law59WheelerDeWittOk =
  let gAc = polyVar {n = 6} FZ
      gBd = polyVar {n = 6} (FS FZ)
      gAd = polyVar {n = 6} (FS (FS FZ))
      gBc = polyVar {n = 6} (FS (FS (FS FZ)))
      gAb = polyVar {n = 6} (FS (FS (FS (FS FZ))))
      gCd = polyVar {n = 6} (FS (FS (FS (FS (FS FZ)))))
      eG  = polyVar {n = 6} FZ
      eM  = polyVar {n = 6} (FS FZ)
  in (scaledDeWittSupermetric gAc gBd gAd gBc gAb gCd ==
      scaledDeWittSupermetric gBd gAc gBc gAd gCd gAb) &&
     (scaledDeWittSupermetric 0 0 0 0 (MkBoxInt 1) (MkBoxInt 1) == MkBoxInt (-2)) &&
     (wheelerDeWittConstraint eG eM (eG + eM) == BoxLeaf)

public export
0 prfLaw59_DeWittSupermetricAndWheelerDeWittZeroConstraint : FinScActionDynamics.GravityAndCosmology.law59WheelerDeWittOk = True
prfLaw59_DeWittSupermetricAndWheelerDeWittZeroConstraint = Refl

--------------------------------------------------------------------------------
-- LAW 59B: COSMOLOGICAL SPARSE `Space 1` WAVE LIGHT-CONE & REVERSIBILITY
--------------------------------------------------------------------------------

public export
unitWaveStencil1D : Box BoxInt (Space 1)
unitWaveStencil1D = spaceUnitAxes {n = 1}

public export
evolveCosmologicalWave1D :
  (steps : Nat) ->
  (hubbleMassSq : BoxInt) ->
  (Box BoxInt (Space 1), Box BoxInt (Space 1)) ->
  (Box BoxInt (Space 1), Box BoxInt (Space 1))
evolveCosmologicalWave1D steps mSq = evolveWaveStencil steps unitWaveStencil1D mSq

public export
law59bCosmologicalWaveOk : Bool
law59bCosmologicalWaveOk =
  let ampP  = polyVar {n = 2} FZ
      mSqP  = polyVar {n = 2} (FS FZ)
      st1P  = singletonBox (the (Space 1) [-1]) (fromInteger 1) <+> singletonBox [1] (fromInteger 1)
      psi0P = singletonBox (the (Space 1) [0]) ampP
      cone  = stepRingWaveStencil st1P BoxLeaf (BoxLeaf, psi0P)
      fwd   = stepRingWaveStencil st1P mSqP (BoxLeaf, psi0P)
      rev   = stepRingWaveStencil st1P mSqP (snd fwd, fst fwd)
  in (lookupBox (the (Space 1) [-1]) (snd cone) == ampP) &&
     (lookupBox (the (Space 1) [0])  (snd cone) == BoxLeaf) &&
     (lookupBox (the (Space 1) [1])  (snd cone) == ampP) &&
     (lookupBox (the (Space 1) [2])  (snd cone) == BoxLeaf) &&
     (fst rev == psi0P) &&
     (snd rev == BoxLeaf)

public export
0 prfLaw59b_CosmologicalWaveLightConeAndReversibility : FinScActionDynamics.GravityAndCosmology.law59bCosmologicalWaveOk = True
prfLaw59b_CosmologicalWaveLightConeAndReversibility = Refl

--------------------------------------------------------------------------------
-- LAW 60: COSMIC GENESIS (`0 = +amp - amp`) & PARAMETER-FREE 3+1D FREEZE-OUT
--------------------------------------------------------------------------------

public export
law60VacuumSplitOk : Bool
law60VacuumSplitOk =
  let r0 = vacuumSplitRoot0D 100
  in (totalMassRecBox r0 == 0) &&
     (boxNonZeroCount (rootEmergentAxes r0) == 1)

public export
0 prfLaw60_VacuumSplitZeroSumGenesis : FinScActionDynamics.GravityAndCosmology.law60VacuumSplitOk = True
prfLaw60_VacuumSplitZeroSumGenesis = Refl

--------------------------------------------------------------------------------
-- LAW 60B: SLOW-ROLL COSMIC INFLATION (`n_s`, `r`) & PLANCK 2018 CONSISTENCY
--------------------------------------------------------------------------------

public export
slowRollSpectralIndexProp : (eps, eta : Proportion) -> Proportion
slowRollSpectralIndexProp eps eta =
  addProportion (subProportion (MkProportion 1 1) (mulProportion (MkProportion 6 1) eps))
                (mulProportion (MkProportion 2 1) eta)

public export
tensorToScalarRatioProp : Proportion -> Proportion
tensorToScalarRatioProp = mulProportion (MkProportion 16 1)

public export
law60bSlowRollInflationOk : Bool
law60bSlowRollInflationOk =
  let eps = MkProportion 1 200
      eta = MkProportion (-1) 400
      ns  = slowRollSpectralIndexProp eps eta
      r   = tensorToScalarRatioProp eps
  in (ns == MkProportion 965 1000) &&
     withinEmpiricalInterval ns cosmicInflationSpectralIndex &&
     (r == MkProportion 2 25) &&
     propGt r (MkProportion 0 1) &&
     propLt r (MkProportion 1 10)

public export
0 prfLaw60b_SlowRollInflationPlanckConsistency : FinScActionDynamics.GravityAndCosmology.law60bSlowRollInflationOk = True
prfLaw60b_SlowRollInflationPlanckConsistency = Refl

||| Runtime verification that a self-bounded `0D` epoch unfolds `1D -> 2D -> 3+1D`
||| and condenses bound-matter residue while preserving `totalMassRecBox == 0`.
public export
checkLaw60_Live3p1DCosmicGenesis : Bool
checkLaw60_Live3p1DCosmicGenesis =
  let ep = freezeUniverseEpoch0D (vacuumSplitRoot0D 100)
  in (boxNonZeroCount (rootEmergentAxes ep.residueState) == 3) &&
     (matterResidueQuadrance ep.residueState > 0) &&
     (totalMassRecBox ep.residueState == 0) &&
     verifyRootBalancedDipoles ep.residueState

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkGravityPart1 : Bool
checkGravityPart1 =
  law52CollapseHierarchyOk && law53KerrPenroseOk && law54HawkingPageOk && law55HawkingEvapOk

public export
checkGravityPart2 : Bool
checkGravityPart2 =
  law56PageCurveOk && law57HolographicBoundOk && law57bFluidStressTraceOk &&
  law58RyuTakayanagiOk && law58bSpinTriadAndAreaOk

public export
checkGravityPart3 : Bool
checkGravityPart3 =
  law59WheelerDeWittOk && law59bCosmologicalWaveOk && law60VacuumSplitOk &&
  law60bSlowRollInflationOk

public export
checkGravityStaticLaws : Bool
checkGravityStaticLaws = checkGravityPart1 && checkGravityPart2 && checkGravityPart3

public export
checkGravityCosmologyLaws : Bool
checkGravityCosmologyLaws =
  checkGravityStaticLaws &&
  checkLaw60_Live3p1DCosmicGenesis
