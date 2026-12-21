module FinScActionDynamics.ThermodynamicsAndInfo

import FinScPhysics

%default total

--------------------------------------------------------------------------------
-- LAW 15: MULTI-SECTOR HELMHOLTZ FREE ENERGY (`F = U - T S`)
--------------------------------------------------------------------------------

public export
helmholtzFreeEnergyBox :
  Ord k =>
  (temp : BoxInt) ->
  (uWeights, sWeights, sectorCounts : Box BoxInt k) ->
  BoxInt
helmholtzFreeEnergyBox temp uWeights sWeights sectorCounts =
  subM uWeights (scaleM temp sWeights) <.> sectorCounts

public export
law15HelmholtzOk : Bool
law15HelmholtzOk =
  let t  = polyVar {n = 5} FZ
      u1 = polyVar {n = 5} (FS FZ)
      u2 = polyVar {n = 5} (FS (FS FZ))
      s1 = polyVar {n = 5} (FS (FS (FS FZ)))
      n1 = polyVar {n = 5} (FS (FS (FS (FS FZ))))
      uW1 : Box BoxInt (Fin 2)
      uW1 = fromSeqBox {n = 2} [3, 5]
      uW2 : Box BoxInt (Fin 2)
      uW2 = fromSeqBox {n = 2} [7, 11]
      sW  : Box BoxInt (Fin 2)
      sW  = fromSeqBox {n = 2} [2, 1]
      cnt : Box BoxInt (Fin 2)
      cnt = fromSeqBox {n = 2} [4, 6]
  in (((u1 + u2) - t * (s1 + s1)) * n1 == (u1 - t * s1) * n1 + (u2 - t * s1) * n1) &&
     (helmholtzFreeEnergyBox 2 (addM uW1 uW2) (addM sW sW) cnt ==
      helmholtzFreeEnergyBox 2 uW1 sW cnt + helmholtzFreeEnergyBox 2 uW2 sW cnt) &&
     (helmholtzFreeEnergyBox 2 uW1 (scaleM (MkBoxInt 3) sW) cnt ==
      helmholtzFreeEnergyBox 6 uW1 sW cnt)

public export
0 prfLaw15_HelmholtzFreeEnergyLinearity : FinScActionDynamics.ThermodynamicsAndInfo.law15HelmholtzOk = True
prfLaw15_HelmholtzFreeEnergyLinearity = Refl

--------------------------------------------------------------------------------
-- LAW 15B: TEMPERATURE-EXPANSION FREE-ENERGY POLYNUMBER & ENTROPY DERIVATIVE
--------------------------------------------------------------------------------

||| Linear Helmholtz expansion `F(T) = U - S * T` encoded as a `PolyNumber` (`RecBox BoxInt`),
||| where `derivePoly` recovers `-S = dF/dT`.
public export
freeEnergyTempPoly : (internalU, entropyS : BoxInt) -> PolyNumber
freeEnergyTempPoly u s =
  singletonRecBox emptyRecBox u + singletonRecBox (scalarKeyRecBox 1) (negate s)

public export
law15bFreeEnergyPolyOk : Bool
law15bFreeEnergyPolyOk =
  let p = freeEnergyTempPoly 100 5
      fDirect = helmholtzFreeEnergyBox 10 (singletonBox (the (Fin 1) FZ) 100)
                  (singletonBox (the (Fin 1) FZ) 5) (singletonBox (the (Fin 1) FZ) 1)
  in isPolyNumber p &&
     (evalPolyAt p (MkBoxInt 10) == MkBoxInt 50) &&
     (evalPolyAt p (MkBoxInt 10) == fDirect) &&
     (negate (evalPolyAt (derivePoly p) (MkBoxInt 10)) == MkBoxInt 5)

public export
0 prfLaw15b_FreeEnergyPolyEvaluationAndEntropyDerivative : FinScActionDynamics.ThermodynamicsAndInfo.law15bFreeEnergyPolyOk = True
prfLaw15b_FreeEnergyPolyEvaluationAndEntropyDerivative = Refl

--------------------------------------------------------------------------------
-- LAW 15C: MONOTONE FREE-ENERGY CASCADE & SECOND-LAW TELESCOPING SUM
--------------------------------------------------------------------------------

public export
freeEnergyDelta : (temp, uBefore, sBefore, uAfter, sAfter : BoxInt) -> BoxInt
freeEnergyDelta temp u0 s0 u1 s1 = (u1 - temp * s1) - (u0 - temp * s0)

public export
isFreeEnergyCascadeMonotone : (temp : BoxInt) -> List (BoxInt, BoxInt) -> Bool
isFreeEnergyCascadeMonotone _    []                         = True
isFreeEnergyCascadeMonotone _    [_]                        = True
isFreeEnergyCascadeMonotone temp ((u0, s0) :: (u1, s1) :: rest) =
  (freeEnergyDelta temp u0 s0 u1 s1 <= MkBoxInt 0) &&
  isFreeEnergyCascadeMonotone temp ((u1, s1) :: rest)

public export
cascadeFreeEnergyDrop : (temp : BoxInt) -> List (BoxInt, BoxInt) -> BoxInt
cascadeFreeEnergyDrop _    []                         = MkBoxInt 0
cascadeFreeEnergyDrop _    [_]                        = MkBoxInt 0
cascadeFreeEnergyDrop temp ((u0, s0) :: (u1, s1) :: rest) =
  freeEnergyDelta temp u0 s0 u1 s1 + cascadeFreeEnergyDrop temp ((u1, s1) :: rest)

public export
law15cEntropicCascadeOk : Bool
law15cEntropicCascadeOk =
  let traj : List (BoxInt, BoxInt)
      traj = [(100, 2), (90, 5), (85, 8)]
  in isFreeEnergyCascadeMonotone 4 traj &&
     not (isFreeEnergyCascadeMonotone 4 [(85, 8), (100, 2)]) &&
     (cascadeFreeEnergyDrop 4 traj == freeEnergyDelta 4 100 2 85 8) &&
     (cascadeFreeEnergyDrop 4 traj == MkBoxInt (-39))

public export
0 prfLaw15c_MonotoneFreeEnergyCascadeTelescoping : FinScActionDynamics.ThermodynamicsAndInfo.law15cEntropicCascadeOk = True
prfLaw15c_MonotoneFreeEnergyCascadeTelescoping = Refl

--------------------------------------------------------------------------------
-- LAW 16: JARZYNSKI WORK-FREE-ENERGY EQUALITY & DISSIPATION
--------------------------------------------------------------------------------

public export
dissipatedWork : (avgW, deltaF : BoxInt) -> BoxInt
dissipatedWork avgW deltaF = avgW - deltaF

public export
fluctuationDissipationWork : (beta, varW : BoxInt) -> BoxInt
fluctuationDissipationWork beta varW = tdiv2Box (beta * varW)

public export
jarzynskiEnsembleRatio : (workSpec : RecBox BoxInt) -> Proportion -> Proportion
jarzynskiEnsembleRatio workSpec fug =
  homogPolyShare workSpec fug workSpec

public export
law16JarzynskiOk : Bool
law16JarzynskiOk =
  let spec = 1 + 2 * polyX + polyX * polyX
  in (dissipatedWork 100 75 == 25) &&
     (fluctuationDissipationWork 2 25 == 25) &&
     (jarzynskiEnsembleRatio spec (MkProportion 1 2) == MkProportion 1 1)

public export
0 prfLaw16_JarzynskiDissipatedWorkAndEnsembleNorm : FinScActionDynamics.ThermodynamicsAndInfo.law16JarzynskiOk = True
prfLaw16_JarzynskiDissipatedWorkAndEnsembleNorm = Refl

--------------------------------------------------------------------------------
-- LAW 16B: INDEPENDENT SUBSYSTEM PARTITION FACTORIZATION & MEAN-ENERGY ADDITIVITY
--------------------------------------------------------------------------------

public export
law16bSubsystemPartitionAdditivityOk : Bool
law16bSubsystemPartitionAdditivityOk =
  let zA  = 1 + 2 * polyX
      zB  = 2 + 3 * polyX
      fug = MkProportion 1 2
  in isPolyNumber (zA * zB) &&
     (levelWeightShare (zA * zB) fug 0 == mulProportion (levelWeightShare zA fug 0) (levelWeightShare zB fug 0)) &&
     (meanEnergyProp (zA * zB) fug == addProportion (meanEnergyProp zA fug) (meanEnergyProp zB fug))

public export
0 prfLaw16b_PartitionFactorizationAndMeanEnergyAdditivity : FinScActionDynamics.ThermodynamicsAndInfo.law16bSubsystemPartitionAdditivityOk = True
prfLaw16b_PartitionFactorizationAndMeanEnergyAdditivity = Refl

--------------------------------------------------------------------------------
-- LAW 17: CROOKS FLUCTUATION PATH-REVERSAL INVARIANT
--------------------------------------------------------------------------------

public export
isCrooksPathReversalValid : (wf, wb, df : BoxInt) -> Bool
isCrooksPathReversalValid wf wb df =
  (wf + wb == 0) && ((wf == df) == (dissipatedWork wf df == 0))

public export
crooksForwardBackwardRatio : (wf, df : Nat) -> Proportion -> Proportion
crooksForwardBackwardRatio wf df fug =
  let num = powNatNum fug.propNum wf * powNatNum fug.propDen df
      den = powNatNum fug.propNum df * powNatNum fug.propDen wf
  in safeAffineProp num den

public export
law17CrooksOk : Bool
law17CrooksOk =
  isCrooksPathReversalValid 10 (-10) 10 &&
  isCrooksPathReversalValid 15 (-15) 10 &&
  (crooksForwardBackwardRatio 3 1 (MkProportion 2 1) == MkProportion 4 1)

public export
0 prfLaw17_CrooksFluctuationPathReversal : FinScActionDynamics.ThermodynamicsAndInfo.law17CrooksOk = True
prfLaw17_CrooksFluctuationPathReversal = Refl

--------------------------------------------------------------------------------
-- LAW 18: ONSAGER RECIPROCAL TRANSPORT & NON-NEGATIVE ENTROPY PRODUCTION
--------------------------------------------------------------------------------

public export
isOnsagerReciprocalBox : Ord k => Box (Box BoxInt k) k -> Bool
isOnsagerReciprocalBox = isSymNested

public export
entropyProductionRateBox : Ord k => Box (Box BoxInt k) k -> Box BoxInt k -> BoxInt
entropyProductionRateBox = metricQuadrance

public export
law18OnsagerOk : Bool
law18OnsagerOk =
  let lMat : Box (Box BoxInt (Fin 2)) (Fin 2)
      lMat = fromListNestedBox [(FZ, FZ, 4), (FZ, FS FZ, 2), (FS FZ, FZ, 2), (FS FZ, FS FZ, 3)]
      xAff : Box BoxInt (Fin 2)
      xAff = fromSeqBox {n = 2} [3, 1]
  in isOnsagerReciprocalBox lMat &&
     (entropyProductionRateBox lMat xAff == 51) &&
     (entropyProductionRateBox lMat xAff >= 0)

public export
0 prfLaw18_OnsagerReciprocalAndPositiveEntropyProduction : FinScActionDynamics.ThermodynamicsAndInfo.law18OnsagerOk = True
prfLaw18_OnsagerReciprocalAndPositiveEntropyProduction = Refl

--------------------------------------------------------------------------------
-- LAW 19: LANDAUER INFORMATION ERASURE COST
--------------------------------------------------------------------------------

||| Erases up to `reqBits` set bits in `reg : Box MultisetBit (Fin n)` and transfers `erased * tScale`
||| from `activeE` into `sinkE`, conserving `activeE + sinkE`.
public export
eraseRegisterBits :
  {n : Nat} ->
  (reqBits : Nat) ->
  (tScale : BoxInt) ->
  (Box MultisetBit (Fin n), BoxInt, BoxInt) ->
  (Box MultisetBit (Fin n), BoxInt, BoxInt)
eraseRegisterBits reqBits tScale (reg, activeE, sinkE) =
  let (nextReg, erased) =
        foldBox (\i, b, (rAcc, rem) =>
                   if rem == 0 || b == EmptyBit
                     then (rAcc, rem)
                     else (setBox i EmptyBit rAcc, minus rem 1))
                (reg, reqBits)
                reg
      actualErased = minus reqBits erased
      heat         = cast actualErased * tScale
  in (nextReg, activeE - heat, sinkE + heat)

public export
law19LandauerOk : Bool
law19LandauerOk =
  let reg0 : Box MultisetBit (Fin 4)
      reg0 = finSupportBox 4
  in case eraseRegisterBits 2 5 (reg0, 30, 0) of
       (reg1, e1, s1) =>
         (boxNonZeroCount reg1 == 2) &&
         (e1 == 20) && (s1 == 10) && (e1 + s1 == 30)

public export
0 prfLaw19_LandauerErasureEnergyConservation : FinScActionDynamics.ThermodynamicsAndInfo.law19LandauerOk = True
prfLaw19_LandauerErasureEnergyConservation = Refl

--------------------------------------------------------------------------------
-- LAW 20: KRAFT-MCMILLAN PREFIX OPTIMALITY & STERN-BROCOT DEPTH
--------------------------------------------------------------------------------

public export
scaledKraftSumBox : (maxLen : Nat) -> Box BoxInt Nat -> Nat
scaledKraftSumBox maxLen =
  foldBox (\len, cnt, acc =>
             if len <= maxLen && cnt > 0
               then acc + boxToNat cnt * powNatNum 2 (minus maxLen len)
               else acc)
          0

public export
isValidPrefixCodeBox : (maxLen : Nat) -> Box BoxInt Nat -> Bool
isValidPrefixCodeBox maxLen codeLens = scaledKraftSumBox maxLen codeLens <= powNatNum 2 maxLen

public export
sternBrocotDepth : (p, q : Nat) -> Nat
sternBrocotDepth p q = go (p + q) p q
  where
    go : Nat -> Nat -> Nat -> Nat
    go Z     _ _ = 0
    go (S f) a b =
      if a == 0 || b == 0 || (a == 1 && b == 1) then 0
      else if a < b then S (go f a (minus b a))
      else S (go f (minus a b) b)

public export
law20KraftPrefixOk : Bool
law20KraftPrefixOk =
  let goodLens = fromListBox [(1, 1), (2, 1), (3, 2)]
      badLens  = singletonBox 1 3
  in isValidPrefixCodeBox 3 goodLens &&
     not (isValidPrefixCodeBox 2 badLens) &&
     (sternBrocotDepth 3 5 == 3)

public export
0 prfLaw20_KraftPrefixCodeAndSternBrocotDepth : FinScActionDynamics.ThermodynamicsAndInfo.law20KraftPrefixOk = True
prfLaw20_KraftPrefixCodeAndSternBrocotDepth = Refl

--------------------------------------------------------------------------------
-- LAW 21: CALLAN-SYMANZIK RG BETA DRAG & FISHER INFORMATION QUADRANCE
--------------------------------------------------------------------------------

public export
rgBetaStepProp : Proportion -> Nat -> Proportion
rgBetaStepProp g drag =
  safeAffineProp (negate g.propNum * cast drag) (g.propDen * (1 + cast drag))

public export
fisherQuadranceSum : Ord k => Box BoxInt k -> Box BoxInt k -> Proportion
fisherQuadranceSum pDist qDist =
  foldBox (\k, pVal, acc =>
             let qVal = lookupBox k qDist
                 diff = pVal - qVal
             in addProportion acc (safeAffineProp (diff * diff) pVal))
          (MkProportion 0 1)
          pDist

public export
law21CallanSymanzikOk : Bool
law21CallanSymanzikOk =
  let p = fromSeqBox {n = 2} [4, 4]
      q = fromSeqBox {n = 2} [3, 5]
  in (rgBetaStepProp (MkProportion 1 2) 1 == MkProportion (-1) 4) &&
     (fisherQuadranceSum p p == MkProportion 0 1) &&
     (fisherQuadranceSum p q == MkProportion 1 2)

public export
0 prfLaw21_CallanSymanzikBetaDragAndFisherMetric : FinScActionDynamics.ThermodynamicsAndInfo.law21CallanSymanzikOk = True
prfLaw21_CallanSymanzikBetaDragAndFisherMetric = Refl

--------------------------------------------------------------------------------
-- LAW 22: 2x2 PLAQUETTE RG COARSE-GRAINING & MAGIC SCALE INVARIANCE
--------------------------------------------------------------------------------

public export
coarseGrainPlaquetteBox : Box BoxInt (Fin 2, Fin 2) -> BoxInt
coarseGrainPlaquetteBox = totalMassBox

public export
law22RGPlaquetteOk : Bool
law22RGPlaquetteOk =
  let plaq : Box BoxInt (Fin 2, Fin 2)
      plaq = fromListBox [((FZ, FZ), 3), ((FZ, FS FZ), 5), ((FS FZ, FZ), (-2)), ((FS FZ, FS FZ), 4)]
      dom  : Box BoxInt (Fin 4)
      dom  = tabulateFinBox (\_ => 1)
      rgOp : Box (Box BoxInt (Fin 4)) (Fin 4)
      rgOp = fromListNestedBox
               [ (FZ, FZ, 1), (FS FZ, FS FZ, 1), (FS (FS FZ), FS (FS FZ), 1), (FS (FS (FS FZ)), FS (FS (FS FZ)), 1) ]
  in (coarseGrainPlaquetteBox plaq == 10) &&
     isMagicBoxOn dom 1 rgOp

public export
0 prfLaw22_RGPlaquetteFluxInvariance : FinScActionDynamics.ThermodynamicsAndInfo.law22RGPlaquetteOk = True
prfLaw22_RGPlaquetteFluxInvariance = Refl

--------------------------------------------------------------------------------
-- LAW 22B: CYCLIC FIRST-LAW WORK-HEAT BALANCE & MULTI-BLOCK RG FLUX CONSERVATION
--------------------------------------------------------------------------------

public export
trajectoryEnergyChange : List (BoxInt, BoxInt) -> BoxInt
trajectoryEnergyChange []              = MkBoxInt 0
trajectoryEnergyChange ((w, q) :: rest) = (w - q) + trajectoryEnergyChange rest

public export
multiBlockPlaquetteFlux : List (Box BoxInt (Fin 2, Fin 2)) -> BoxInt
multiBlockPlaquetteFlux []          = MkBoxInt 0
multiBlockPlaquetteFlux (b :: rest) = coarseGrainPlaquetteBox b + multiBlockPlaquetteFlux rest

public export
law22bFluctuationAndMultiBlockRGOk : Bool
law22bFluctuationAndMultiBlockRGOk =
  let cyc : List (BoxInt, BoxInt)
      cyc = [(12, 5), (-3, 4), (6, 6)]
      b1  : Box BoxInt (Fin 2, Fin 2)
      b1  = fromListBox [((FZ, FZ), 3), ((FZ, FS FZ), 5), ((FS FZ, FZ), (-2)), ((FS FZ, FS FZ), 4)]
      b2  : Box BoxInt (Fin 2, Fin 2)
      b2  = fromListBox [((FZ, FZ), 1), ((FZ, FS FZ), (-2)), ((FS FZ, FZ), 6), ((FS FZ, FS FZ), 2)]
  in (trajectoryEnergyChange cyc == MkBoxInt 0) &&
     (multiBlockPlaquetteFlux [b1, b2] == coarseGrainPlaquetteBox (addM b1 b2))

public export
0 prfLaw22b_CyclicFirstLawAndMultiBlockRGFixedPoint : FinScActionDynamics.ThermodynamicsAndInfo.law22bFluctuationAndMultiBlockRGOk = True
prfLaw22b_CyclicFirstLawAndMultiBlockRGFixedPoint = Refl

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkThermodynamicsPart1 : Bool
checkThermodynamicsPart1 =
  law15HelmholtzOk && law15bFreeEnergyPolyOk && law15cEntropicCascadeOk && law16JarzynskiOk

public export
checkThermodynamicsPart2 : Bool
checkThermodynamicsPart2 =
  law16bSubsystemPartitionAdditivityOk && law17CrooksOk && law18OnsagerOk && law19LandauerOk

public export
checkThermodynamicsPart3 : Bool
checkThermodynamicsPart3 =
  law20KraftPrefixOk && law21CallanSymanzikOk && law22RGPlaquetteOk && law22bFluctuationAndMultiBlockRGOk

public export
checkThermodynamicsInfoLaws : Bool
checkThermodynamicsInfoLaws =
  checkThermodynamicsPart1 && checkThermodynamicsPart2 && checkThermodynamicsPart3
