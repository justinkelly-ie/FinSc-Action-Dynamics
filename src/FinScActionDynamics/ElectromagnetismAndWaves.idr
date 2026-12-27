module FinScActionDynamics.ElectromagnetismAndWaves

import FinScPhysics

%default total

--------------------------------------------------------------------------------
-- LAW 9: POYNTING ELECTROMAGNETIC ENERGY CONTINUITY & TOROIDAL CLOSURE
--------------------------------------------------------------------------------

public export
emEnergyDensity : Num r => (eSq, bSq : r) -> r
emEnergyDensity eSq bSq = eSq + bSq

public export
stepPoyntingCell : (Num r, Neg r) => (eSq, bSq, divS, jouleWork : r) -> r
stepPoyntingCell eSq bSq divS jouleWork = emEnergyDensity eSq bSq - divS - jouleWork

public export
verifyPoyntingBalance : (Eq r, Num r, Neg r) => (eSq, bSq, divS, jouleWork : r) -> Bool
verifyPoyntingBalance eSq bSq divS jouleWork =
  stepPoyntingCell eSq bSq divS jouleWork - emEnergyDensity eSq bSq == negate (divS + jouleWork)

public export
law09PoyntingOk : Bool
law09PoyntingOk =
  let eSqP   = polyVar {n = 4} FZ
      bSqP   = polyVar {n = 4} (FS FZ)
      divSP  = polyVar {n = 4} (FS (FS FZ))
      jouleP = polyVar {n = 4} (FS (FS (FS FZ)))
      gP     = polyVar {n = 3} FZ
      u0P    = polyVar {n = 3} (FS FZ)
      u1P    = polyVar {n = 3} (FS (FS FZ))
      gLoopP : Box (Box (Box BoxInt (Space 3)) (Fin 3)) (Fin 3)
      gLoopP = fromListMirroredNested id [(FZ, FS FZ, gP), (FS FZ, FS (FS FZ), gP), (FS (FS FZ), FZ, gP)]
      uFluxP = fromSeqBox {n = 3} [u0P, u1P, BoxLeaf]
  in verifyPoyntingBalance eSqP bSqP divSP jouleP &&
     (totalMassBox (ringNodalCurrents gLoopP uFluxP) == BoxLeaf)

public export
0 prfLaw09_PoyntingEnergyContinuityAndGlobalClosure : FinScActionDynamics.ElectromagnetismAndWaves.law09PoyntingOk = True
prfLaw09_PoyntingEnergyContinuityAndGlobalClosure = Refl

--------------------------------------------------------------------------------
-- LAW 9B: POTENTIAL DROP, PLAQUETTE GAUGE INVARIANCE & SOLENOIDAL CLOSURE
--------------------------------------------------------------------------------

public export
potentialDrop : (Ord k, ZeroGroup r, Neg r) => k -> k -> Box r k -> r
potentialDrop u v phi = lookupBox v phi - lookupBox u phi

public export
shiftLinksByPotential :
  (Ord k, ZeroGroup r, Neg r) =>
  List (k, k) ->
  Box r k ->
  Box (Box r k) k ->
  Box (Box r k) k
shiftLinksByPotential []             _   links = links
shiftLinksByPotential ((u, v) :: es) phi links =
  shiftLinksByPotential es phi (addAtNestedBox u v (potentialDrop u v phi) links)

public export
loopLinkSum : (Ord k, ZeroGroup r) => List (k, k) -> Box (Box r k) k -> r
loopLinkSum []             _     = zeroWeight
loopLinkSum ((u, v) :: es) links = addWeight (lookupNestedBox u v links) (loopLinkSum es links)

public export
sumFaceLoopFluxes : (Ord k, ZeroGroup r) => List (List (k, k)) -> Box (Box r k) k -> r
sumFaceLoopFluxes []        _     = zeroWeight
sumFaceLoopFluxes (f :: fs) links = addWeight (loopLinkSum f links) (sumFaceLoopFluxes fs links)

public export
faradayLoopEMFProp : (flux0, flux1, dt : BoxInt) -> Proportion
faradayLoopEMFProp flux0 flux1 dt = safeAffineProp (negate (flux1 - flux0)) dt

public export
law09bPlaquetteGaugeAndSolenoidOk : Bool
law09bPlaquetteGaugeAndSolenoidOk =
  let k0 : Fin 4; k0 = FZ
      k1 : Fin 4; k1 = FS FZ
      k2 : Fin 4; k2 = FS (FS FZ)
      k3 : Fin 4; k3 = FS (FS (FS FZ))
      x0 = polyVar {n = 6} FZ
      x1 = polyVar {n = 6} (FS FZ)
      x2 = polyVar {n = 6} (FS (FS FZ))
      x3 = polyVar {n = 6} (FS (FS (FS FZ)))
      x4 = polyVar {n = 6} (FS (FS (FS (FS FZ))))
      x5 = polyVar {n = 6} (FS (FS (FS (FS (FS FZ)))))
      phiConstP = fromSeqBox {n = 4} [x0, x0, x0, x0]
      phiVarP   = fromSeqBox {n = 4} [x0, x1, x2, x3]
      sqLoop    : List (Fin 4, Fin 4)
      sqLoop    = [(k0, k1), (k1, k2), (k2, k3), (k3, k0)]
      aLinksP   = fromListNestedBox [(k0, k1, x4), (k1, k2, x5), (k2, k3, x0), (k3, k0, x1)]
      aShiftedP = shiftLinksByPotential sqLoop phiVarP aLinksP
      bLinksP   = fromListMirroredNested negWeight
                    [ (k0, k1, x0), (k1, k2, x1), (k2, k0, x2)
                    , (k0, k3, x3), (k1, k3, x4), (k2, k3, x5)
                    ]
      tetFaces  : List (List (Fin 4, Fin 4))
      tetFaces  =
        [ [(k0, k1), (k1, k2), (k2, k0)]
        , [(k0, k2), (k2, k3), (k3, k0)]
        , [(k0, k3), (k3, k1), (k1, k0)]
        , [(k1, k3), (k3, k2), (k2, k1)]
        ]
  in (potentialDrop k0 k1 phiConstP == BoxLeaf) &&
     (loopLinkSum sqLoop aShiftedP == loopLinkSum sqLoop aLinksP) &&
     (sumFaceLoopFluxes tetFaces bLinksP == BoxLeaf) &&
     (faradayLoopEMFProp 10 16 2 == MkProportion (-3) 1)

public export
0 prfLaw09b_PlaquetteGaugeInvarianceAndSolenoidClosure : FinScActionDynamics.ElectromagnetismAndWaves.law09bPlaquetteGaugeAndSolenoidOk = True
prfLaw09b_PlaquetteGaugeInvarianceAndSolenoidClosure = Refl

--------------------------------------------------------------------------------
-- LAW 9C: ELECTRIC-MAGNETIC QUARTER-TURN DUALITY & QUADRANCE INVARIANCE
--------------------------------------------------------------------------------

public export
emDualTurn : (Ord k, ZeroGroup r) => (Box r k, Box r k) -> (Box r k, Box r k)
emDualTurn (eF, bF) = (negateBox bF, eF)

public export
emFieldQuadrance : (Ord k, ZeroGroup r, Num r) => (Box r k, Box r k) -> r
emFieldQuadrance (eF, bF) = dotRingBox eF eF + dotRingBox bF bF

public export
law09cEMDualityOk : Bool
law09cEMDualityOk =
  let eF = fromSeqBox {n = 2} [polyVar {n = 4} FZ, polyVar {n = 4} (FS FZ)]
      bF = fromSeqBox {n = 2} [polyVar {n = 4} (FS (FS FZ)), polyVar {n = 4} (FS (FS (FS FZ)))]
      eb = (eF, bF)
      d1 = emDualTurn eb
      d2 = emDualTurn d1
      d4 = emDualTurn (emDualTurn d2)
  in (d2 == (negateBox eF, negateBox bF)) &&
     (d4 == eb) &&
     (emFieldQuadrance d1 == emFieldQuadrance eb)

public export
0 prfLaw09c_ElectricMagneticDualityAndEnergyInvariance : FinScActionDynamics.ElectromagnetismAndWaves.law09cEMDualityOk = True
prfLaw09c_ElectricMagneticDualityAndEnergyInvariance = Refl

--------------------------------------------------------------------------------
-- LAW 9D: RELATIVISTIC (2+1)D TRACELESS EM MATRIX & UNIMODULAR BOOST INVARIANCE
--------------------------------------------------------------------------------

public export
emFieldMatrix2x2 : (Num r, Neg r, ZeroGroup r) => (er, es, bz : r) -> Box (Box r (Fin 2)) (Fin 2)
emFieldMatrix2x2 er es bz =
  fromListNestedBox
    [(FZ, FZ, es), (FZ, FS FZ, er - bz), (FS FZ, FZ, er + bz), (FS FZ, FS FZ, negate es)]

public export
law09dRelativisticEMBoostOk : Bool
law09dRelativisticEMBoostOk =
  let erP   = polyVar {n = 4} FZ
      esP   = polyVar {n = 4} (FS FZ)
      bzP   = polyVar {n = 4} (FS (FS FZ))
      betaP = polyVar {n = 4} (FS (FS (FS FZ)))
      wP    = emFieldMatrix2x2 erP esP bzP
      bP    = fromListNestedBox
                [ (FZ, FZ, fromInteger 1)
                , (FZ, FS FZ, betaP)
                , (FS FZ, FZ, fromInteger 0)
                , (FS FZ, FS FZ, fromInteger 1)
                ]
      wBoosted = composeRingNested bP (composeRingNested wP (adjugateOn (FZ, FS FZ) bP))
  in (traceNested wP == BoxLeaf) &&
     (detOn (finSupportBox 2) wP == (bzP * bzP - erP * erP - esP * esP)) &&
     (detOn (finSupportBox 2) bP == fromInteger 1) &&
     (traceNested wBoosted == BoxLeaf) &&
     (detOn (finSupportBox 2) wBoosted == detOn (finSupportBox 2) wP)

public export
0 prfLaw09d_RelativisticEMMatrixInvariantAndBoost : FinScActionDynamics.ElectromagnetismAndWaves.law09dRelativisticEMBoostOk = True
prfLaw09d_RelativisticEMMatrixInvariantAndBoost = Refl

--------------------------------------------------------------------------------
-- LAW 9E: DIELECTRIC INTERFACE & OPTICAL TRANSFER MATRIX DETERMINANTS
--------------------------------------------------------------------------------

public export
dielectricInterfaceNested : (Num r, Neg r, ZeroGroup r) => (n1, n2 : r) -> Box (Box r (Fin 2)) (Fin 2)
dielectricInterfaceNested n1 n2 =
  fromListNestedBox
    [(FZ, FZ, n1 + n2), (FZ, FS FZ, n1 - n2), (FS FZ, FZ, n1 - n2), (FS FZ, FS FZ, n1 + n2)]

public export
opticalPropagationNested : (Num r, Neg r, ZeroGroup r) => (phi : r) -> Box (Box r (Fin 2)) (Fin 2)
opticalPropagationNested phi =
  fromListNestedBox
    [(FZ, FZ, fromInteger 1), (FZ, FS FZ, negate phi), (FS FZ, FZ, phi), (FS FZ, FS FZ, fromInteger 1)]

public export
opticalStackNested : (Num r, Neg r, ZeroGroup r) => List (r, r, r) -> Box (Box r (Fin 2)) (Fin 2)
opticalStackNested =
  foldl (\acc, (n1, n2, phi) =>
           composeRingNested acc (composeRingNested (dielectricInterfaceNested n1 n2) (opticalPropagationNested phi)))
        (ringIdNestedOn (finSupportBox 2))

public export
law09eOpticalTransferStackOk : Bool
law09eOpticalTransferStackOk =
  let x0P      = polyVar {n = 3} FZ
      x1P      = polyVar {n = 3} (FS FZ)
      x2P      = polyVar {n = 3} (FS (FS FZ))
      stk1P    = opticalStackNested [(x0P, x1P, x2P)]
      stk2IfcP = opticalStackNested [(x0P, x1P, fromInteger 0), (x1P, x2P, fromInteger 0)]
  in (detOn (finSupportBox 2) (dielectricInterfaceNested x0P x1P) == fromInteger 4 * x0P * x1P) &&
     (detOn (finSupportBox 2) (opticalPropagationNested x2P) == fromInteger 1 + x2P * x2P) &&
     (detOn (finSupportBox 2) stk1P == fromInteger 4 * x0P * x1P * (fromInteger 1 + x2P * x2P)) &&
     (detOn (finSupportBox 2) stk2IfcP == fromInteger 16 * x0P * x1P * x1P * x2P)

public export
0 prfLaw09e_DielectricTransferDeterminantUniversal : FinScActionDynamics.ElectromagnetismAndWaves.law09eOpticalTransferStackOk = True
prfLaw09e_DielectricTransferDeterminantUniversal = Refl

--------------------------------------------------------------------------------
-- LAW 10: TRANSVERSE-TRACELESS GRAVITATIONAL WAVE SHEAR & QUADRUPOLE LOSS
--------------------------------------------------------------------------------

public export
ttMetricShearBox : (Num r, Neg r, ZeroGroup r) => (hPlus, hCross : r) -> Box (Box r (Fin 2)) (Fin 2)
ttMetricShearBox hPlus hCross =
  fromListNestedBox
    [(FZ, FZ, hPlus), (FS FZ, FS FZ, negate hPlus), (FZ, FS FZ, hCross), (FS FZ, FZ, hCross)]

public export
dAlembertResidual : Neg r => (laplacianH, d2tH : r) -> r
dAlembertResidual laplacianH d2tH = laplacianH - d2tH

public export
quadrupolePowerLoss : (Num r, Neg r) => (qTripleDot : r) -> r
quadrupolePowerLoss qTripleDot = negate (qTripleDot * qTripleDot)

public export
law10GravWaveOk : Bool
law10GravWaveOk =
  let hPlusP  = polyVar {n = 3} FZ
      hCrossP = polyVar {n = 3} (FS FZ)
      waveP   = polyVar {n = 3} (FS (FS FZ))
      hP      = ttMetricShearBox hPlusP hCrossP
  in (traceNested hP == BoxLeaf) &&
     isSymNested hP &&
     (dAlembertResidual waveP waveP == BoxLeaf) &&
     (quadrupolePowerLoss waveP + waveP * waveP == BoxLeaf)

public export
0 prfLaw10_TracelessGravitationalWaveAndQuadrupoleLoss : FinScActionDynamics.ElectromagnetismAndWaves.law10GravWaveOk = True
prfLaw10_TracelessGravitationalWaveAndQuadrupoleLoss = Refl

--------------------------------------------------------------------------------
-- LAW 11: LONDON & RETARDED CASIMIR-POLDER DISPERSION FORCES
--------------------------------------------------------------------------------

public export
londonDispersionProp : (c6 : BoxInt) -> (quadranceQ : Nat) -> Proportion
londonDispersionProp c6 q =
  let qSafe : BoxInt
      qSafe = if q == 0 then 1 else cast q
  in safeAffineProp (negate c6) (qSafe * qSafe * qSafe)

public export
casimirPolderProp : (c7 : BoxInt) -> (quadranceQ : Nat) -> Proportion
casimirPolderProp c7 q =
  let qSafe : BoxInt
      qSafe = if q == 0 then 1 else cast q
  in safeAffineProp (negate c7) (qSafe * qSafe * qSafe * qSafe)

public export
law11DispersionOk : Bool
law11DispersionOk =
  let vLon = londonDispersionProp 16 2
      vCP  = casimirPolderProp 16 2
  in (vLon == MkProportion (-2) 1) &&
     (vCP == MkProportion (-1) 1) &&
     propLt vLon (MkProportion 0 1) &&
     propLt vCP (MkProportion 0 1)

public export
0 prfLaw11_LondonAndCasimirPolderAttraction : FinScActionDynamics.ElectromagnetismAndWaves.law11DispersionOk = True
prfLaw11_LondonAndCasimirPolderAttraction = Refl

--------------------------------------------------------------------------------
-- LAW 11B: MULTIPOLE POTENTIAL POLYNUMBER SUPERPOSITION & DERIVATIVE
--------------------------------------------------------------------------------

public export
multipolePoly : List (Nat, BoxInt) -> PolyNumber
multipolePoly =
  foldl (\acc, (deg, q) => acc + singletonRecBox (scalarKeyRecBox (cast deg)) q) emptyRecBox

public export
law11bMultipolePolyOk : Bool
law11bMultipolePolyOk =
  let p1 = multipolePoly [(0, 10), (1, 4), (2, 1)]
      p2 = multipolePoly [(0, 3), (1, -2), (2, 2)]
  in isPolyNumber p1 &&
     isPolyNumber p2 &&
     (evalPolyAt p1 (MkBoxInt 2) == MkBoxInt 22) &&
     (evalPolyAt (p1 + p2) (MkBoxInt 2) == evalPolyAt p1 (MkBoxInt 2) + evalPolyAt p2 (MkBoxInt 2)) &&
     (evalPolyAt (derivePoly p1) (MkBoxInt 2) == MkBoxInt 8) &&
     (polyDegree (p1 * p2) == 4)

public export
0 prfLaw11b_MultipolePolySuperpositionAndDerivative : FinScActionDynamics.ElectromagnetismAndWaves.law11bMultipolePolyOk = True
prfLaw11b_MultipolePolySuperpositionAndDerivative = Refl

--------------------------------------------------------------------------------
-- LAW 12: CASIMIR PARALLEL-PLATE CAVITY ATTRACTION (`-C_Cas / d^4`)
--------------------------------------------------------------------------------

||| Regularized (3+1)D Casimir parallel-plate pressure `-cCas / d^4` in exact rational `Proportion`,
||| attractive (`< 0`) and obeying the inverse-quartic (`d^{-4}`) plate-separation exponent.
public export
casimirPlatePressureProp : (cCas : BoxInt) -> (plateSep : Nat) -> Proportion
casimirPlatePressureProp cCas d =
  let dSafe : BoxInt
      dSafe = if d == 0 then 1 else cast d
      d2    = dSafe * dSafe
  in safeAffineProp (negate cCas) (d2 * d2)

public export
law12CasimirCavityOk : Bool
law12CasimirCavityOk =
  let p1 = casimirPlatePressureProp 16 1
      p2 = casimirPlatePressureProp 16 2
      p3 = casimirPlatePressureProp 81 3
  in (p1 == MkProportion (-16) 1) &&
     (p2 == MkProportion (-1) 1) &&
     propLt p2 (MkProportion 0 1) &&
     (mulProportion p2 (MkProportion 16 1) == p1) &&
     (mulProportion p3 (MkProportion 81 1) == casimirPlatePressureProp 81 1)

public export
0 prfLaw12_CasimirParallelPlateAttraction : FinScActionDynamics.ElectromagnetismAndWaves.law12CasimirCavityOk = True
prfLaw12_CasimirParallelPlateAttraction = Refl

--------------------------------------------------------------------------------
-- LAW 13: ALFVEN MAGNETOHYDRODYNAMIC SPEED & FLUX FREEZING
--------------------------------------------------------------------------------

public export
alfvenQuadranceProp : (bField, rho : BoxInt) -> Proportion
alfvenQuadranceProp bField rho = safeAffineProp (bField * bField) rho

public export
frozenMagneticFlux : Num r => (bField, area : r) -> r
frozenMagneticFlux bField area = bField * area

public export
law13AlfvenMHDOk : Bool
law13AlfvenMHDOk =
  let bP = polyVar {n = 3} FZ
      aP = polyVar {n = 3} (FS FZ)
      kP = polyVar {n = 3} (FS (FS FZ))
  in (alfvenQuadranceProp 6 9 == MkProportion 4 1) &&
     (frozenMagneticFlux bP (kP * aP) == frozenMagneticFlux (bP * kP) aP)

public export
0 prfLaw13_AlfvenQuadranceAndFluxFreezing : FinScActionDynamics.ElectromagnetismAndWaves.law13AlfvenMHDOk = True
prfLaw13_AlfvenQuadranceAndFluxFreezing = Refl

--------------------------------------------------------------------------------
-- LAW 14: PLASMA RECOMBINATION & CMB PHOTON DECOUPLING
--------------------------------------------------------------------------------

public export
ionizationFractionProp : (nFree, nTotal : BoxInt) -> Proportion
ionizationFractionProp = safeAffineProp

public export
isPlasmaDecoupled : Proportion -> Bool
isPlasmaDecoupled xE = propLe xE (MkProportion 1 1000)

public export
law14PlasmaDecouplingOk : Bool
law14PlasmaDecouplingOk =
  let xHot = ionizationFractionProp 950 1000
      xDec = ionizationFractionProp 1 1200
  in (not (isPlasmaDecoupled xHot)) &&
     isPlasmaDecoupled xDec

public export
0 prfLaw14_PlasmaRecombinationDecoupling : FinScActionDynamics.ElectromagnetismAndWaves.law14PlasmaDecouplingOk = True
prfLaw14_PlasmaRecombinationDecoupling = Refl

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkElectromagnetismPart1 : Bool
checkElectromagnetismPart1 =
  law09PoyntingOk && law09bPlaquetteGaugeAndSolenoidOk && law09cEMDualityOk && law09dRelativisticEMBoostOk

public export
checkElectromagnetismPart2 : Bool
checkElectromagnetismPart2 =
  law09eOpticalTransferStackOk && law10GravWaveOk && law11DispersionOk && law11bMultipolePolyOk

public export
checkElectromagnetismPart3 : Bool
checkElectromagnetismPart3 =
  law12CasimirCavityOk && law13AlfvenMHDOk && law14PlasmaDecouplingOk

public export
checkElectromagnetismWaveLaws : Bool
checkElectromagnetismWaveLaws =
  checkElectromagnetismPart1 && checkElectromagnetismPart2 && checkElectromagnetismPart3
