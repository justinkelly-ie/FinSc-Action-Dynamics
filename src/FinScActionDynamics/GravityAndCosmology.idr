module FinScActionDynamics.GravityAndCosmology

import FinScPhysics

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
kerrSubExtremalMargin : (mass, spinA : BoxInt) -> BoxInt
kerrSubExtremalMargin mass spinA = mass * mass - spinA * spinA

public export
kerrErgosphereRadius : (mass : BoxInt) -> BoxInt
kerrErgosphereRadius mass = 2 * mass

public export
penroseExtractedEnergy : (eInitial, eCaptured : BoxInt) -> BoxInt
penroseExtractedEnergy eInitial eCaptured = (eInitial - eCaptured) - eInitial

public export
law53KerrPenroseOk : Bool
law53KerrPenroseOk =
  (kerrSubExtremalMargin 5 3 == 16) &&
  (kerrErgosphereRadius 5 == 10) &&
  (penroseExtractedEnergy 20 (-7) == 7)

public export
0 prfLaw53_KerrErgosphereAndPenroseExtraction : FinScActionDynamics.GravityAndCosmology.law53KerrPenroseOk = True
prfLaw53_KerrErgosphereAndPenroseExtraction = Refl

--------------------------------------------------------------------------------
-- LAW 54: HAWKING-PAGE ADS THERMAL-TO-BLACK-HOLE PHASE TRANSITION
--------------------------------------------------------------------------------

public export
hawkingPageFreeEnergyDiff : (critT, scale, temp : BoxInt) -> BoxInt
hawkingPageFreeEnergyDiff critT scale temp = (critT - temp) * scale

public export
isBlackHolePhaseDominant : (critT, scale, temp : BoxInt) -> Bool
isBlackHolePhaseDominant critT scale temp = hawkingPageFreeEnergyDiff critT scale temp < 0

public export
law54HawkingPageOk : Bool
law54HawkingPageOk =
  (hawkingPageFreeEnergyDiff 50 10 30 > 0) &&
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

||| Runtime verification that a self-bounded `0D` epoch unfolds `1D -> 2D -> 3+1D`
||| and condenses Shape 5 relic matter while preserving `totalMassRecBox == 0`.
public export
checkLaw60_Live3p1DCosmicGenesis : Bool
checkLaw60_Live3p1DCosmicGenesis =
  let ep = freezeHereditaryEpoch0D (vacuumSplitRoot0D 100)
  in (boxNonZeroCount (rootEmergentAxes ep.relicState) == 3) &&
     (relicSelfQuadrance ep.relicState > 0) &&
     (totalMassRecBox ep.relicState == 0) &&
     verifyRootBalancedDipoles ep.relicState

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
  law56PageCurveOk && law57HolographicBoundOk && law58RyuTakayanagiOk && law59WheelerDeWittOk

public export
checkGravityCosmologyLaws : Bool
checkGravityCosmologyLaws =
  checkGravityPart1 &&
  checkGravityPart2 &&
  law60VacuumSplitOk &&
  checkLaw60_Live3p1DCosmicGenesis
