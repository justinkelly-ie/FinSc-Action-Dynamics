module FinScActionDynamics.CondensedAndLattice

import FinScPhysics

%default total

--------------------------------------------------------------------------------
-- LAW 30: GAUSSIAN LINK VARIABLES & WILSON LOOP GAUGE INVARIANCE
--------------------------------------------------------------------------------

||| Maps `Fin 4` (`0:+1, 1:+i, 2:-1, 3:-i`) to `2 x 2` `Fin 2` `planarBlock` phase matrices.
public export
gaussianPhaseMatrix : Fin 4 -> Box (Box BoxInt (Fin 2)) (Fin 2)
gaussianPhaseMatrix FZ               = planarBlock 1 0 0 0
gaussianPhaseMatrix (FS FZ)          = planarBlock 0 1 0 0
gaussianPhaseMatrix (FS (FS FZ))     = planarBlock (-1) 0 0 0
gaussianPhaseMatrix (FS (FS (FS _))) = planarBlock 0 (-1) 0 0

||| Applies site gauge transformation `g_u * U_uv * g_v^{-1}` to a 3-link triangle.
public export
gaugeTransformTriangle :
  (g0, g1, g2, u01, u12, u20 : Box (Box BoxInt (Fin 2)) (Fin 2)) ->
  Box (Box BoxInt (Fin 2)) (Fin 2)
gaugeTransformTriangle g0 g1 g2 u01 u12 u20 =
  let l01 = composeNested g0 (composeNested u01 (adjugateOn (FZ, FS FZ) g1))
      l12 = composeNested g1 (composeNested u12 (adjugateOn (FZ, FS FZ) g2))
      l20 = composeNested g2 (composeNested u20 (adjugateOn (FZ, FS FZ) g0))
  in composeNested l01 (composeNested l12 l20)

public export
law30GaussianWilsonOk : Bool
law30GaussianWilsonOk =
  let u01 = gaussianPhaseMatrix (FS FZ)
      u12 = gaussianPhaseMatrix (FS FZ)
      u20 = gaussianPhaseMatrix (FS (FS (FS FZ)))
      g0  = gaussianPhaseMatrix (FS (FS FZ))
      g1  = gaussianPhaseMatrix (FS FZ)
      g2  = gaussianPhaseMatrix (FS (FS (FS FZ)))
      w0  = composeNested u01 (composeNested u12 u20)
      wG  = gaugeTransformTriangle g0 g1 g2 u01 u12 u20
  in (signedTraceShare 2 (adjugateOn (FZ, FS FZ)) w0 == signedTraceShare 2 (adjugateOn (FZ, FS FZ)) wG) &&
     (detOn (finSupportBox 2) u01 == 1)

public export
0 prfLaw30_GaussianWilsonLoopGaugeInvariance : FinScActionDynamics.CondensedAndLattice.law30GaussianWilsonOk = True
prfLaw30_GaussianWilsonLoopGaugeInvariance = Refl

--------------------------------------------------------------------------------
-- LAW 30B: QTT 1 LINEAR BILATERAL FLUX TRANSFER & RESOURCE CONSERVATION
--------------------------------------------------------------------------------

||| Transfers signed flux `w` at `site` from `src` to `dst` into a linear `LPair`,
||| conserving total multiset weight across the boundary.
public export
transferFluxLinear :
  (Ord k, ZeroGroup r) =>
  k ->
  r ->
  (Box r k, Box r k) ->
  LPair (Box r k) (Box r k)
transferFluxLinear site w (src, dst) =
  addAtKeyBox site (negWeight w) src # addAtKeyBox site w dst

||| Sends `w` across the boundary and returns it via the dual reverse transfer.
public export
roundTripFluxLinear :
  (Ord k, ZeroGroup r) =>
  k ->
  r ->
  (Box r k, Box r k) ->
  LPair (Box r k) (Box r k)
roundTripFluxLinear site w endpoints =
  case transferFluxLinear site w endpoints of
    (src1 # dst1) =>
      case transferFluxLinear site w (dst1, src1) of
        (dst2 # src2) => (src2 # dst2)

public export
law30bLinearFluxTransferOk : Bool
law30bLinearFluxTransferOk =
  let s0 = fromSeqBox {n = 2} [polyVar {n = 5} FZ, polyVar {n = 5} (FS FZ)]
      d0 = fromSeqBox {n = 2} [polyVar {n = 5} (FS (FS FZ)), polyVar {n = 5} (FS (FS (FS FZ)))]
      wP = polyVar {n = 5} (FS (FS (FS (FS FZ))))
      step1Ok = case transferFluxLinear FZ wP (s0, d0) of
                  (s1 # d1) => totalMassBox s1 + totalMassBox d1 == totalMassBox s0 + totalMassBox d0
      step2Ok = case roundTripFluxLinear FZ wP (s0, d0) of
                  (s2 # d2) => (s2 == s0) && (d2 == d0)
  in step1Ok && step2Ok

public export
0 prfLaw30b_LinearBilateralFluxConservation : FinScActionDynamics.CondensedAndLattice.law30bLinearFluxTransferOk = True
prfLaw30b_LinearBilateralFluxConservation = Refl

--------------------------------------------------------------------------------
-- LAW 30C: FIN 3 TRACELESS COLOR-GENERATOR COMMUTATOR ALGEBRA (SU(3))
--------------------------------------------------------------------------------

||| Eight traceless `Fin 3` color-charge generator matrices (`lambda_1`..`lambda_8`)
||| represented directly as nested `Box (Box BoxInt (Fin 3)) (Fin 3)`.
public export
su3GeneratorBox : Fin 8 -> Box (Box BoxInt (Fin 3)) (Fin 3)
su3GeneratorBox i =
  let c0 : Fin 3; c0 = FZ
      c1 : Fin 3; c1 = FS FZ
      c2 : Fin 3; c2 = FS (FS FZ)
  in case i of
       FZ                             => twoKeySwap c0 c1
       FS FZ                          => twoKeySkew c0 c1
       FS (FS FZ)                     => twoKeyDiag c0 c1
       FS (FS (FS FZ))                => twoKeySwap c0 c2
       FS (FS (FS (FS FZ)))           => twoKeySkew c0 c2
       FS (FS (FS (FS (FS FZ))))      => twoKeySwap c1 c2
       FS (FS (FS (FS (FS (FS FZ))))) => twoKeySkew c1 c2
       _                              => twoKeyDiag c0 c2 <+> twoKeyDiag c1 c2

public export
law30cSu3GeneratorAlgebraOk : Bool
law30cSu3GeneratorAlgebraOk =
  let l1 = su3GeneratorBox FZ
      l2 = su3GeneratorBox (FS FZ)
      l3 = su3GeneratorBox (FS (FS FZ))
      l4 = su3GeneratorBox (FS (FS (FS FZ)))
      l5 = su3GeneratorBox (FS (FS (FS (FS FZ))))
      l6 = su3GeneratorBox (FS (FS (FS (FS (FS FZ)))))
      l7 = su3GeneratorBox (FS (FS (FS (FS (FS (FS FZ))))))
      l8 = su3GeneratorBox (FS (FS (FS (FS (FS (FS (FS FZ)))))))
      tr14 = (traceNested l1 == 0) && (traceNested l2 == 0) && (traceNested l3 == 0) && (traceNested l4 == 0)
      tr58 = (traceNested l5 == 0) && (traceNested l6 == 0) && (traceNested l7 == 0) && (traceNested l8 == 0)
      brOk = (commutatorNested l1 l2 == scaleM (MkBoxInt 2) l3) &&
             (commutatorNested l1 l3 == scaleM (MkBoxInt 2) l2) &&
             (commutatorNested l4 l5 == addM l3 l8) &&
             (commutatorNested l6 l7 == subM l8 l3)
  in tr14 && tr58 && brOk

public export
0 prfLaw30c_Su3TracelessGeneratorsAndCommutators : FinScActionDynamics.CondensedAndLattice.law30cSu3GeneratorAlgebraOk = True
prfLaw30c_Su3TracelessGeneratorsAndCommutators = Refl

--------------------------------------------------------------------------------
-- LAW 31: QUANTIZED PLAQUETTE FLUX ON T^2 (CHERN NUMBER)
--------------------------------------------------------------------------------

public export
quantizedPlaquetteFlux : Ord k => (berryFluxes : Box BoxInt k) -> (fluxQuantum : BoxInt) -> BoxInt
quantizedPlaquetteFlux berryFluxes fluxQuantum =
  if boxIsZero fluxQuantum then 0 else totalMassBox berryFluxes `div` fluxQuantum

public export
law31PlaquetteFluxQuantizationOk : Bool
law31PlaquetteFluxQuantizationOk =
  let fineFlux : Box BoxInt (Fin 4)
      fineFlux = fromSeqBox {n = 4} [2, 3, -1, 4]
  in (quantizedPlaquetteFlux fineFlux 4 == 2) &&
     (quantizedPlaquetteFlux (singletonBox (the (Fin 4) FZ) (totalMassBox fineFlux)) 4 == 2)

public export
0 prfLaw31_PlaquetteFluxQuantizationAndSubdivision : FinScActionDynamics.CondensedAndLattice.law31PlaquetteFluxQuantizationOk = True
prfLaw31_PlaquetteFluxQuantizationAndSubdivision = Refl

--------------------------------------------------------------------------------
-- LAW 32: PARITY-ODD CHERN-SIMONS PHOTON MASS
--------------------------------------------------------------------------------

public export
parityOddPhotonMass : Num r => (level, couplingSq : r) -> r
parityOddPhotonMass level couplingSq = level * couplingSq

public export
isPhotonMassParityOdd : (Eq r, Num r, Neg r) => (level, couplingSq : r) -> Bool
isPhotonMassParityOdd level couplingSq =
  parityOddPhotonMass (negate level) couplingSq == negate (parityOddPhotonMass level couplingSq)

public export
law32ParityOddPhotonMassOk : Bool
law32ParityOddPhotonMassOk =
  let kP   = polyVar {n = 2} FZ
      gSqP = polyVar {n = 2} (FS FZ)
  in (parityOddPhotonMass BoxLeaf gSqP == BoxLeaf) &&
     isPhotonMassParityOdd kP gSqP

public export
0 prfLaw32_ParityOddPhotonMassAndZeroLimit : FinScActionDynamics.CondensedAndLattice.law32ParityOddPhotonMassOk = True
prfLaw32_ParityOddPhotonMassAndZeroLimit = Refl

--------------------------------------------------------------------------------
-- LAW 33: BULK Z_2 PARITY TO EDGE CONDUCTANCE CORRESPONDENCE
--------------------------------------------------------------------------------

public export
edgeChannelsFromBulkZ2 : MultisetBit -> BoxInt
edgeChannelsFromBulkZ2 EmptyBit = 0
edgeChannelsFromBulkZ2 OneBit   = 1

public export
quantizedEdgeConductance : Num r => MultisetBit -> (conductanceQuantum : r) -> r
quantizedEdgeConductance bulkZ2 g0 = fromInteger (unwrapBox (edgeChannelsFromBulkZ2 bulkZ2)) * g0

public export
law33BulkEdgeParityOk : Bool
law33BulkEdgeParityOk =
  let g0P = polyVar {n = 1} FZ
  in (edgeChannelsFromBulkZ2 EmptyBit == 0) &&
     (edgeChannelsFromBulkZ2 OneBit == 1) &&
     (quantizedEdgeConductance OneBit g0P == g0P) &&
     (quantizedEdgeConductance EmptyBit g0P == BoxLeaf)

public export
0 prfLaw33_BulkParityEdgeChannelCorrespondence : FinScActionDynamics.CondensedAndLattice.law33BulkEdgeParityOk = True
prfLaw33_BulkParityEdgeChannelCorrespondence = Refl

--------------------------------------------------------------------------------
-- LAW 34: KITAEV TORIC CODE Z_2 STRING ENDPOINT ANNIHILATION
--------------------------------------------------------------------------------

||| Accumulates open-string endpoints in `Box MultisetBit k`:
||| interior shared vertices cancel via `OneBit + OneBit = EmptyBit`.
public export
z2StringEndpoints : Ord k => List (k, k) -> Box MultisetBit k
z2StringEndpoints =
  foldl (\acc, (vA, vB) => addAtKeyBox vA OneBit (addAtKeyBox vB OneBit acc)) BoxLeaf

public export
law34Z2StringEndpointsOk : Bool
law34Z2StringEndpointsOk =
  let p0 : Space 2; p0 = [0, 0]
      p1 : Space 2; p1 = [1, 0]
      p2 : Space 2; p2 = [1, 1]
      p3 : Space 2; p3 = [0, 1]
      openPath   = z2StringEndpoints [(p0, p1), (p1, p2)]
      closedLoop = z2StringEndpoints [(p0, p1), (p1, p2), (p2, p3), (p3, p0)]
  in (boxNonZeroCount openPath == 2) &&
     (lookupBox p0 openPath == OneBit) &&
     (lookupBox p2 openPath == OneBit) &&
     (closedLoop == BoxLeaf)

public export
0 prfLaw34_Z2OpenStringAndClosedLoopAnnihilation : FinScActionDynamics.CondensedAndLattice.law34Z2StringEndpointsOk = True
prfLaw34_Z2OpenStringAndClosedLoopAnnihilation = Refl

--------------------------------------------------------------------------------
-- LAW 35: FRACTIONAL QUANTUM HALL LAUGHLIN CHARGE & ANYON PERIOD
--------------------------------------------------------------------------------

public export
laughlinChargeProp : (p, q : Nat) -> Proportion
laughlinChargeProp p q = safeAffineProp (cast p) (cast q)

public export
anyonicBraidingPeriod : (q : Nat) -> Nat
anyonicBraidingPeriod q = 2 * q

public export
law35FQHOk : Bool
law35FQHOk =
  (laughlinChargeProp 1 3 == MkProportion 1 3) &&
  (laughlinChargeProp 2 5 == MkProportion 2 5) &&
  (anyonicBraidingPeriod 3 == 6)

public export
0 prfLaw35_FractionalQuantumHallChargeAndAnyonPeriod : FinScActionDynamics.CondensedAndLattice.law35FQHOk = True
prfLaw35_FractionalQuantumHallChargeAndAnyonPeriod = Refl

--------------------------------------------------------------------------------
-- LAW 36: DISSIPATIONLESS HALL VISCOSITY STRESS TENSOR
--------------------------------------------------------------------------------

public export
hallViscosityProp : (meanSpin : BoxInt) -> (filling : Proportion) -> Proportion
hallViscosityProp meanSpin filling =
  safeAffineProp (meanSpin * filling.propNum) (4 * filling.propDen)

public export
hallViscosityStressBox : BoxInt -> Box (Box BoxInt (Fin 2)) (Fin 2)
hallViscosityStressBox eta = scaleM eta (twoKeySkew FZ (FS FZ))

public export
law36HallViscosityOk : Bool
law36HallViscosityOk =
  let i0 : Fin 2
      i0 = FZ
      i1 : Fin 2
      i1 = FS FZ
      v1 = polyVar {n = 2} i0
      v2 = polyVar {n = 2} i1
      s  : Box (Box (Box BoxInt (Space 2)) (Fin 2)) (Fin 2)
      s  = fromListMirroredNested negate [(i0, i1, v1)]
      s01 = lookupNestedBox i0 i1 s
      s10 = lookupNestedBox i1 i0 s
  in (hallViscosityProp 3 (MkProportion 1 3) == MkProportion 1 4) &&
     (hallViscosityStressBox 4 == fromListMirroredNested negate [(i0, i1, MkBoxInt (-4))]) &&
     ((v1 * (s01 * v2) + v2 * (s10 * v1)) == BoxLeaf)

public export
0 prfLaw36_HallViscosityZeroDissipationUniversal : FinScActionDynamics.CondensedAndLattice.law36HallViscosityOk = True
prfLaw36_HallViscosityZeroDissipationUniversal = Refl

--------------------------------------------------------------------------------
-- LAW 37: LANDAUER-BUETTIKER MULTI-TERMINAL CONDUCTANCE & CURRENT CONSERVATION
--------------------------------------------------------------------------------

public export
multiTerminalCurrents : (Ord k, ZeroGroup r, Num r) => Box (Box r k) k -> Box r k -> Box r k
multiTerminalCurrents = ringNodalCurrents

public export
law37LandauerBuettikerOk : Bool
law37LandauerBuettikerOk =
  let g01 = polyVar {n = 6} FZ
      g02 = polyVar {n = 6} (FS FZ)
      g12 = polyVar {n = 6} (FS (FS FZ))
      v0  = polyVar {n = 6} (FS (FS (FS FZ)))
      v1  = polyVar {n = 6} (FS (FS (FS (FS FZ))))
      v2  = polyVar {n = 6} (FS (FS (FS (FS (FS FZ)))))
      g3  : Box (Box (Box BoxInt (Space 6)) (Fin 3)) (Fin 3)
      g3  = fromListMirroredNested id [(FZ, FS FZ, g01), (FZ, FS (FS FZ), g02), (FS FZ, FS (FS FZ), g12)]
      v   = fromSeqBox {n = 3} [v0, v1, v2]
      vU  = fromSeqBox {n = 3} [v0, v0, v0]
  in isSymNested g3 &&
     (totalMassBox (multiTerminalCurrents g3 v) == BoxLeaf) &&
     (multiTerminalCurrents g3 vU == BoxLeaf)

public export
0 prfLaw37_LandauerBuettikerReciprocityAndCurrentConservation : FinScActionDynamics.CondensedAndLattice.law37LandauerBuettikerOk = True
prfLaw37_LandauerBuettikerReciprocityAndCurrentConservation = Refl

--------------------------------------------------------------------------------
-- LAW 38: SUPERCONDUCTING FLUX QUANTIZATION & AC JOSEPHSON PHASE STEP
--------------------------------------------------------------------------------

public export
trappedFluxQuanta : Num r => (windingN, phi0 : r) -> r
trappedFluxQuanta windingN phi0 = windingN * phi0

public export
stepJosephsonPhaseMod : (phi, voltage, period : BoxInt) -> BoxInt
stepJosephsonPhaseMod phi voltage period =
  if period <= 0 then phi + 2 * voltage else (phi + 2 * voltage) `mod` period

public export
law38FluxJosephsonOk : Bool
law38FluxJosephsonOk =
  let n1P   = polyVar {n = 3} FZ
      n2P   = polyVar {n = 3} (FS FZ)
      phi0P = polyVar {n = 3} (FS (FS FZ))
  in (trappedFluxQuanta (n1P + n2P) phi0P == trappedFluxQuanta n1P phi0P + trappedFluxQuanta n2P phi0P) &&
     (stepJosephsonPhaseMod 7 3 10 == 3)

public export
0 prfLaw38_FluxQuantizationAndJosephsonPeriodicity : FinScActionDynamics.CondensedAndLattice.law38FluxJosephsonOk = True
prfLaw38_FluxQuantizationAndJosephsonPeriodicity = Refl

--------------------------------------------------------------------------------
-- LAW 39: BCS SUPERCONDUCTING PAIRING GAP & CONDENSATION SAVING
--------------------------------------------------------------------------------

public export
bcsPairingGap : (debye, coupling, dos : BoxInt) -> BoxInt
bcsPairingGap debye coupling dos =
  let g = coupling * dos
  in if g + 10 > 0 then (2 * debye * g) `div` (g + 10) else 0

public export
bcsCondensationEnergy : (dos, gap : BoxInt) -> BoxInt
bcsCondensationEnergy dos gap = negate (tdiv2Box (dos * gap * gap))

public export
law39BCSGapOk : Bool
law39BCSGapOk =
  let gap = bcsPairingGap 50 2 5
      eC  = bcsCondensationEnergy 5 gap
  in (gap == 50) && (eC < 0)

public export
0 prfLaw39_BCSGapAndNegativeCondensationEnergy : FinScActionDynamics.CondensedAndLattice.law39BCSGapOk = True
prfLaw39_BCSGapAndNegativeCondensationEnergy = Refl

--------------------------------------------------------------------------------
-- LAW 40: D2Q9 LATTICE FLUID MASS & MOMENTUM CONSERVATION
--------------------------------------------------------------------------------

public export
d2q9Velocity : Fin 9 -> Space 2
d2q9Velocity FZ                                                 = [0, 0]
d2q9Velocity (FS FZ)                                            = [1, 0]
d2q9Velocity (FS (FS FZ))                                       = [0, 1]
d2q9Velocity (FS (FS (FS FZ)))                                  = [-1, 0]
d2q9Velocity (FS (FS (FS (FS FZ))))                             = [0, -1]
d2q9Velocity (FS (FS (FS (FS (FS FZ)))))                        = [1, 1]
d2q9Velocity (FS (FS (FS (FS (FS (FS FZ))))))                   = [-1, 1]
d2q9Velocity (FS (FS (FS (FS (FS (FS (FS FZ)))))))              = [-1, -1]
d2q9Velocity (FS (FS (FS (FS (FS (FS (FS (FS _))))))))         = [1, -1]

public export
d2q9Mass : ZeroGroup r => Box r (Fin 9) -> r
d2q9Mass = totalMassBox

public export
d2q9Momentum : (ZeroGroup r, Num r, Neg r) => Box r (Fin 9) -> (r, r)
d2q9Momentum =
  foldBox (\dir, pop, (px, py) =>
             let [vx, vy] = d2q9Velocity dir
                 sx       = fromInteger (unwrapBox (signedToBoxInt vx))
                 sy       = fromInteger (unwrapBox (signedToBoxInt vy))
             in (px + pop * sx, py + pop * sy))
          (zeroWeight, zeroWeight)

public export
law40D2Q9FluidOk : Bool
law40D2Q9FluidOk =
  let f0     = polyVar {n = 4} FZ
      f1     = polyVar {n = 4} (FS FZ)
      f5     = polyVar {n = 4} (FS (FS FZ))
      delta  = polyVar {n = 4} (FS (FS (FS FZ)))
      baseP  = fromListBox [(the (Fin 9) FZ, f0), (FS FZ, f1), (FS (FS (FS (FS (FS FZ)))), f5)]
      collP  = fromListBox
                 [ (the (Fin 9) (FS FZ), delta)
                 , (FS (FS (FS FZ)), delta)
                 , (FS (FS FZ), negate delta)
                 , (FS (FS (FS (FS FZ))), negate delta)
                 ]
      postP  = baseP <+> collP
  in (d2q9Mass postP == d2q9Mass baseP) &&
     (d2q9Momentum postP == d2q9Momentum baseP)

public export
0 prfLaw40_D2Q9LatticeFluidMassMomentumConservation : FinScActionDynamics.CondensedAndLattice.law40D2Q9FluidOk = True
prfLaw40_D2Q9LatticeFluidMassMomentumConservation = Refl

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkCondensedPart1 : Bool
checkCondensedPart1 =
  law30GaussianWilsonOk && law30bLinearFluxTransferOk && law30cSu3GeneratorAlgebraOk && law31PlaquetteFluxQuantizationOk

public export
checkCondensedPart2 : Bool
checkCondensedPart2 =
  law32ParityOddPhotonMassOk && law33BulkEdgeParityOk && law34Z2StringEndpointsOk && law35FQHOk

public export
checkCondensedPart3 : Bool
checkCondensedPart3 =
  law36HallViscosityOk && law37LandauerBuettikerOk && law38FluxJosephsonOk

public export
checkCondensedPart4 : Bool
checkCondensedPart4 =
  law39BCSGapOk && law40D2Q9FluidOk

public export
checkCondensedLatticeLaws : Bool
checkCondensedLatticeLaws =
  checkCondensedPart1 && checkCondensedPart2 && checkCondensedPart3 && checkCondensedPart4
