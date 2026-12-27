module FinScActionDynamics.ActionMechanics

import FinScPhysics

%default total

--------------------------------------------------------------------------------
-- LAW 1: DISCRETE STATIONARY ACTION & GEODESIC LEAST ACTION
--------------------------------------------------------------------------------

||| Per-step discrete Lagrangian terms `Box BoxInt (Fin (S n))` along a finite trajectory.
public export
stepActionTerms :
  {n : Nat} ->
  Ord k =>
  Box (Box BoxInt k) k ->
  RecBox BoxInt ->
  Box (Box BoxInt k) (Fin (S (S n))) ->
  Box BoxInt (Fin (S n))
stepActionTerms {n} g pot traj =
  tabulateFinBox {n = S n} (\t => stepLagrangian g pot (lookupBox (weakenFin t) traj) (lookupBox (FS t) traj))
  where
    weakenFin : {m : Nat} -> Fin m -> Fin (S m)
    weakenFin FZ     = FZ
    weakenFin (FS i) = FS (weakenFin i)

||| Applies an equal-and-opposite perturbation `(+delta, -delta)` at step `t` via `addAtKeyBox`,
||| canceling identically under `[+delta, -delta] = []`.
public export
varyStepAction :
  {n : Nat} ->
  ZeroGroup r =>
  Fin (S n) ->
  r ->
  Box r (Fin (S n)) ->
  Box r (Fin (S n))
varyStepAction t delta terms = addAtKeyBox t (negWeight delta) (addAtKeyBox t delta terms)

public export
law01StationaryActionOk : Bool
law01StationaryActionOk =
  let t0P    = polyVar {n = 3} FZ
      t1P    = polyVar {n = 3} (FS FZ)
      deltaP = polyVar {n = 3} (FS (FS FZ))
      termsP = fromSeqBox {n = 2} [t0P, t1P]
      traj   : Box (Box BoxInt (Fin 2)) (Fin 3)
      traj   = fromSeqBox {n = 3} [fromSeqBox {n = 2} [0, 0], fromSeqBox {n = 2} [2, 1], fromSeqBox {n = 2} [4, 2]]
      terms  = stepActionTerms (blueMetric {n = 2}) emptyRecBox traj
  in (varyStepAction (the (Fin 2) FZ) deltaP termsP == termsP) &&
     (varyStepAction (the (Fin 2) (FS FZ)) deltaP termsP == termsP) &&
     (totalMassBox terms == trajectoryAction (blueMetric {n = 2}) emptyRecBox traj)

public export
0 prfLaw01_StationaryActionPerturbationCancels : FinScActionDynamics.ActionMechanics.law01StationaryActionOk = True
prfLaw01_StationaryActionPerturbationCancels = Refl

public export
law01bGeodesicLeastActionOk : Bool
law01bGeodesicLeastActionOk =
  let g2   = blueMetric {n = 2}
      q0P  = fromSeqBox {n = 2} [polyVar {n = 4} FZ, polyVar {n = 4} (FS FZ)]
      vP   = fromSeqBox {n = 2} [polyVar {n = 4} (FS (FS FZ)), polyVar {n = 4} (FS (FS (FS FZ)))]
      q1P  = q0P <+> vP
      q2P  = q1P <+> vP
      q0   = fromSeqBox {n = 2} [0, 0]
      q1   = fromSeqBox {n = 2} [2, 1]
      q1b  = fromSeqBox {n = 2} [2, 3]
      q2   = fromSeqBox {n = 2} [4, 2]
      sGeo = trajectoryAction g2 emptyRecBox (fromSeqBox {n = 3} [q0, q1, q2])
      sBnt = trajectoryAction g2 emptyRecBox (fromSeqBox {n = 3} [q0, q1b, q2])
  in (actModuleNestedR g2 (discreteAccel q0P q1P q2P) == BoxLeaf) &&
     (sGeo < sBnt) &&
     (stationarityResidual g2 emptyRecBox q0 q1 q2 == BoxLeaf)

public export
0 prfLaw01b_GeodesicLeastAction : FinScActionDynamics.ActionMechanics.law01bGeodesicLeastActionOk = True
prfLaw01b_GeodesicLeastAction = Refl

--------------------------------------------------------------------------------
-- LAW 2: NOETHER DISCRETE MOMENTUM CONSERVATION
--------------------------------------------------------------------------------

public export
isNoetherMomentumConserved :
  (Ord k, MultisetAlgebra c v) =>
  Box (Box c k) k ->
  (q0, q1, q2 : Box v k) ->
  Bool
isNoetherMomentumConserved g q0 q1 q2 =
  canonicalMomentum g q0 q1 == canonicalMomentum g q1 q2

public export
law02NoetherMomentumOk : Bool
law02NoetherMomentumOk =
  let g2  = blueMetric {n = 2}
      q0P = fromSeqBox {n = 2} [polyVar {n = 4} FZ, polyVar {n = 4} (FS FZ)]
      vP  = fromSeqBox {n = 2} [polyVar {n = 4} (FS (FS FZ)), polyVar {n = 4} (FS (FS (FS FZ)))]
      q1P = q0P <+> vP
      q2P = q1P <+> vP
  in isNoetherMomentumConserved g2 q0P q1P q2P &&
     (canonicalMomentum g2 q0P q1P == vP)

public export
0 prfLaw02_NoetherMomentumConservation : FinScActionDynamics.ActionMechanics.law02NoetherMomentumOk = True
prfLaw02_NoetherMomentumConservation = Refl

--------------------------------------------------------------------------------
-- LAW 3: SYMPLECTIC LEAPFROG VS DISSIPATIVE CONTACT DYNAMICS
--------------------------------------------------------------------------------

public export
phaseHamiltonian :
  Ord k =>
  Box (Box BoxInt k) k ->
  RecBox BoxInt ->
  (Box BoxInt k, Box BoxInt k) ->
  BoxInt
phaseHamiltonian g pot (q, p) = metricQuadrance g p + polyPotBox pot q

||| Dissipative contact step adding linear velocity drag `gamma * p`.
public export
stepContactShear :
  Ord k =>
  RecBox BoxInt ->
  BoxInt ->
  (Box BoxInt k, Box BoxInt k) ->
  (Box BoxInt k, Box BoxInt k)
stepContactShear pot gamma (q, p) =
  let qNext = addM q p
      pNext = subM (subM p (polyGradBox pot qNext)) (scaleM gamma p)
  in (qNext, pNext)

public export
freeLeapfrogStep : (Ord k, ZeroGroup r) => (Box r k, Box r k) -> (Box r k, Box r k)
freeLeapfrogStep (q, p) = (q <+> p, p)

public export
law03SymplecticVsContactOk : Bool
law03SymplecticVsContactOk =
  let q0P    = singletonBox (the (Fin 1) FZ) (polyVar {n = 2} FZ)
      p0P    = singletonBox (the (Fin 1) FZ) (polyVar {n = 2} (FS FZ))
      qp0P   = (q0P, p0P)
      qpSymP = iterateN 4 freeLeapfrogStep qp0P
      qpRevP = flipPhaseMomentum (iterateN 4 freeLeapfrogStep (flipPhaseMomentum qpSymP))
      g1P    = singletonNestedBox (the (Fin 1) FZ) FZ (fromInteger 1)
      g1     = blueMetric {n = 1}
      pot    = emptyRecBox
      qp0    = (fromSeqBox {n = 1} [0], fromSeqBox {n = 1} [4])
      qpCon  = iterateN 2 (stepContactShear pot 1) qp0
  in (metricRingQuadrance g1P (snd qpSymP) == metricRingQuadrance g1P p0P) &&
     (qpRevP == qp0P) &&
     (phaseHamiltonian g1 pot qpCon < phaseHamiltonian g1 pot qp0)

public export
0 prfLaw03_SymplecticVsContactDissipation : FinScActionDynamics.ActionMechanics.law03SymplecticVsContactOk = True
prfLaw03_SymplecticVsContactDissipation = Refl

--------------------------------------------------------------------------------
-- LAW 4: CHROMOGEOMETRIC TRIAD & COMPANION SPREAD OBSERVABLES
--------------------------------------------------------------------------------

||| Exact chromogeometric quadrance triad `(Q_Blue, Q_Red, Q_Green)` over any ring.
public export
chromoTriad : (Num r, Neg r) => r -> r -> (r, r, r)
chromoTriad x y = (x * x + y * y, x * x - y * y, fromInteger 2 * x * y)

||| Companion spread matrix `[[2 Q_Red, -Q_Blue], [Q_Blue, 0]]` over `Fin 2`.
public export
companionSpreadMatrix : (Num r, Neg r, ZeroGroup r) => r -> r -> Box (Box r (Fin 2)) (Fin 2)
companionSpreadMatrix x y =
  let (qB, qR, _) = chromoTriad x y
  in fromListNestedBox [(FZ, FZ, fromInteger 2 * qR), (FZ, FS FZ, negate qB), (FS FZ, FZ, qB)]

public export
law04ChromoTriadUniversalOk : Bool
law04ChromoTriadUniversalOk =
  let x = polyVar {n = 2} FZ
      y = polyVar {n = 2} (FS FZ)
      (qB, qR, qG) = chromoTriad x y
  in (sq qR + sq qG) == sq qB

public export
0 prfLaw04_ChromoPythagoreanTriadUniversal : FinScActionDynamics.ActionMechanics.law04ChromoTriadUniversalOk = True
prfLaw04_ChromoPythagoreanTriadUniversal = Refl

public export
law04bCompanionSpreadUniversalOk : Bool
law04bCompanionSpreadUniversalOk =
  let x = polyVar {n = 2} FZ
      y = polyVar {n = 2} (FS FZ)
      (qB, qR, qG) = chromoTriad x y
      m = companionSpreadMatrix x y
      d = detOn (finSupportBox 2) m
      tr = traceNested m
  in (d == sq qB) && ((sq tr - fromInteger 4 * d) == negate (fromInteger 4 * sq qG))

public export
0 prfLaw04b_CompanionSpreadDetDiscriminantUniversal : FinScActionDynamics.ActionMechanics.law04bCompanionSpreadUniversalOk = True
prfLaw04b_CompanionSpreadDetDiscriminantUniversal = Refl

--------------------------------------------------------------------------------
-- LAW 5: RATIONAL KEPLER THIRD LAW (`T^2 = a^3`)
--------------------------------------------------------------------------------

public export
keplerHarmonicResidual : (Num r, Neg r) => r -> r -> r
keplerHarmonicResidual t a = t * t - a * a * a

public export
isKeplerHarmonicOrbit : (Eq r, Num r, Neg r) => ZeroGroup r => r -> r -> Bool
isKeplerHarmonicOrbit t a = isZero (keplerHarmonicResidual t a)

public export
law05RationalKeplerOk : Bool
law05RationalKeplerOk =
  let k = polyVar {n = 1} FZ
      tUni = k * k * k
      aUni = k * k
  in isKeplerHarmonicOrbit (the BoxInt 8) 4 &&
     isKeplerHarmonicOrbit (the BoxInt 27) 9 &&
     (keplerHarmonicResidual tUni aUni == BoxLeaf)

public export
0 prfLaw05_RationalKeplerThirdLaw : FinScActionDynamics.ActionMechanics.law05RationalKeplerOk = True
prfLaw05_RationalKeplerThirdLaw = Refl

--------------------------------------------------------------------------------
-- LAW 6: RATIONAL SNELL REFRACTION (`n1^2 s1 = n2^2 s2`)
--------------------------------------------------------------------------------

public export
snellSpreadResidual : (Num r, Neg r) => r -> r -> r -> r -> r
snellSpreadResidual n1 s1 n2 s2 = n1 * n1 * s1 - n2 * n2 * s2

public export
snellRefractedSpreadProp : BoxInt -> BoxInt -> Proportion -> Proportion
snellRefractedSpreadProp n1 n2 s1 =
  safeAffineProp (n1 * n1 * s1.propNum) (n2 * n2 * s1.propDen)

public export
law06RationalSnellOk : Bool
law06RationalSnellOk =
  let n1P = polyVar {n = 3} FZ
      n2P = polyVar {n = 3} (FS FZ)
      kP  = polyVar {n = 3} (FS (FS FZ))
      s2  = snellRefractedSpreadProp 2 3 (MkProportion 9 10)
  in (snellSpreadResidual n1P (n2P * n2P * kP) n2P (n1P * n1P * kP) == BoxLeaf) &&
     (s2 == MkProportion 4 10)

public export
0 prfLaw06_RationalSnellRefraction : FinScActionDynamics.ActionMechanics.law06RationalSnellOk = True
prfLaw06_RationalSnellRefraction = Refl

--------------------------------------------------------------------------------
-- LAW 7: 3-TORUS PERIODIC MINIMUM-IMAGE DISPLACEMENT
--------------------------------------------------------------------------------

public export
minImageDelta : (c1, c2, boxLen : BoxInt) -> BoxInt
minImageDelta c1 c2 boxLen =
  if boxLen <= 0
    then c1 - c2
    else let halfL = tdiv2Box boxLen
             raw   = (c1 - c2 + halfL) `mod` boxLen
         in raw - halfL

public export
toroidalDisplacement : BoxInt -> Box BoxInt (Fin n) -> Box BoxInt (Fin n) -> Box BoxInt (Fin n)
toroidalDisplacement boxLen p1 p2 =
  mapPruneBox (\d => minImageDelta d 0 boxLen) (subM p1 p2)

public export
toroidalQuadrance : {n : Nat} -> BoxInt -> Box BoxInt (Fin n) -> Box BoxInt (Fin n) -> BoxInt
toroidalQuadrance boxLen p1 p2 =
  metricQuadrance (blueMetric {n}) (toroidalDisplacement boxLen p1 p2)

public export
law07ToroidalMinImageOk : Bool
law07ToroidalMinImageOk =
  let p1 = fromSeqBox {n = 3} [1, 2, 9]
      p2 = fromSeqBox {n = 3} [9, 2, 1]
  in (minImageDelta 1 9 10 == 2) &&
     (toroidalQuadrance 10 p1 p2 == 8)

public export
0 prfLaw07_ToroidalMinimumImageWrap : FinScActionDynamics.ActionMechanics.law07ToroidalMinImageOk = True
prfLaw07_ToroidalMinimumImageWrap = Refl

--------------------------------------------------------------------------------
-- LAW 7B: PAIRWISE TOROIDAL 2-BODY FORCE ANTISYMMETRY & MOMENTUM CONSERVATION
--------------------------------------------------------------------------------

||| Pairwise gravitational force `(numVec, den)` on `T^n` in exact rational form,
||| guaranteeing exact action-reaction antisymmetry `F(p1, p2) = -F(p2, p1)` without division truncation.
public export
toroidalPairForce :
  {n : Nat} ->
  (gMassProd, epsSq, boxLen : BoxInt) ->
  (p1, p2 : Box BoxInt (Fin n)) ->
  (Box BoxInt (Fin n), BoxInt)
toroidalPairForce {n} gMassProd epsSq boxLen p1 p2 =
  let disp = toroidalDisplacement boxLen p2 p1
      q    = metricQuadrance (blueMetric {n}) disp + epsSq
      den  = if q <= 0 then MkBoxInt 1 else q
  in (scaleM gMassProd disp, den)

public export
stepToroidalTwoBodyKick :
  {n : Nat} ->
  (gMassProd, epsSq, boxLen : BoxInt) ->
  (p1, p2, v1, v2 : Box BoxInt (Fin n)) ->
  (Box BoxInt (Fin n), Box BoxInt (Fin n))
stepToroidalTwoBodyKick gMassProd epsSq boxLen p1 p2 v1 v2 =
  ( addM v1 (fst (toroidalPairForce gMassProd epsSq boxLen p1 p2))
  , addM v2 (fst (toroidalPairForce gMassProd epsSq boxLen p2 p1))
  )

public export
pairActionReactionKick : (Ord k, ZeroGroup r) => (force12, v1, v2 : Box r k) -> (Box r k, Box r k)
pairActionReactionKick f12 v1 v2 = (v1 <+> f12, subBox v2 f12)

public export
law07bToroidalTwoBodyMomentumOk : Bool
law07bToroidalTwoBodyMomentumOk =
  let fP   = singletonBox (the (Fin 1) FZ) (polyVar {n = 3} FZ)
      v1P  = singletonBox (the (Fin 1) FZ) (polyVar {n = 3} (FS FZ))
      v2P  = singletonBox (the (Fin 1) FZ) (polyVar {n = 3} (FS (FS FZ)))
      kP   = pairActionReactionKick fP v1P v2P
      p1   : Box BoxInt (Fin 3); p1 = fromSeqBox {n = 3} [1, 2, 9]
      p2   : Box BoxInt (Fin 3); p2 = fromSeqBox {n = 3} [9, 4, 1]
      v1   : Box BoxInt (Fin 3); v1 = fromSeqBox {n = 3} [3, -1, 2]
      v2   : Box BoxInt (Fin 3); v2 = fromSeqBox {n = 3} [-1, 4, 0]
      f12  = toroidalPairForce 24 1 10 p1 p2
      f21  = toroidalPairForce 24 1 10 p2 p1
      kick = stepToroidalTwoBodyKick 24 1 10 p1 p2 v1 v2
  in ((fst kP <+> snd kP) == (v1P <+> v2P)) &&
     (snd f12 == snd f21) &&
     (addM (fst f12) (fst f21) == BoxLeaf) &&
     (addM (fst kick) (snd kick) == addM v1 v2)

public export
0 prfLaw07b_ToroidalTwoBodyMomentumConservation : FinScActionDynamics.ActionMechanics.law07bToroidalTwoBodyMomentumOk = True
prfLaw07b_ToroidalTwoBodyMomentumConservation = Refl

--------------------------------------------------------------------------------
-- LAW 8: GALACTIC RADIAL ENCLOSED MASS & FLAT ROTATION ASYMPTOTE
--------------------------------------------------------------------------------

public export
enclosedRadialMass : Box BoxInt BoxInt -> BoxInt -> BoxInt
enclosedRadialMass profile rMax = totalMassBox (filterBox (<= rMax) profile)

public export
circularVelocityQuadranceProp : Box BoxInt BoxInt -> BoxInt -> Proportion
circularVelocityQuadranceProp profile r = safeAffineProp (enclosedRadialMass profile r) r

public export
law08GalacticRotationOk : Bool
law08GalacticRotationOk =
  let haloProf : Box BoxInt BoxInt
      haloProf = fromListBox [(2, 10), (4, 10), (6, 10), (8, 10)]
      coreProf : Box BoxInt BoxInt
      coreProf = singletonBox 1 10
  in (circularVelocityQuadranceProp haloProf 2 == MkProportion 5 1) &&
     (circularVelocityQuadranceProp haloProf 4 == MkProportion 5 1) &&
     (circularVelocityQuadranceProp haloProf 8 == MkProportion 5 1) &&
     propLt (circularVelocityQuadranceProp coreProf 8) (circularVelocityQuadranceProp coreProf 2)

public export
0 prfLaw08_FlatGalacticRotationAsymptote : FinScActionDynamics.ActionMechanics.law08GalacticRotationOk = True
prfLaw08_FlatGalacticRotationAsymptote = Refl

--------------------------------------------------------------------------------
-- LAW 8B: CORE + HALO MULTISET ADDITIVITY & ROTATION CROSSOVER
--------------------------------------------------------------------------------

public export
law08bGalacticCrossoverOk : Bool
law08bGalacticCrossoverOk =
  let coreProf : Box BoxInt BoxInt
      coreProf = singletonBox (MkBoxInt 1) (MkBoxInt 12)
      haloProf : Box BoxInt BoxInt
      haloProf = fromListBox [(2, 4), (4, 8), (6, 8), (8, 8)]
      compProf : Box BoxInt BoxInt
      compProf = coreProf <+> haloProf
  in (enclosedRadialMass compProf 6 == enclosedRadialMass coreProf 6 + enclosedRadialMass haloProf 6) &&
     (circularVelocityQuadranceProp compProf 4 ==
      addProportion (circularVelocityQuadranceProp coreProf 4) (circularVelocityQuadranceProp haloProf 4)) &&
     propGt (circularVelocityQuadranceProp coreProf 2) (circularVelocityQuadranceProp haloProf 2) &&
     propGt (circularVelocityQuadranceProp haloProf 8) (circularVelocityQuadranceProp coreProf 8)

public export
0 prfLaw08b_GalacticCoreHaloAdditivityAndCrossover : FinScActionDynamics.ActionMechanics.law08bGalacticCrossoverOk = True
prfLaw08b_GalacticCoreHaloAdditivityAndCrossover = Refl

--------------------------------------------------------------------------------
-- LAW 8C: GRAVITATIONAL DEFLECTION & PROJECTIVE MULTI-LENS COMPOSITION
--------------------------------------------------------------------------------

public export
gravitationalDeflectionProp : (gravG, mass, impactB, drag : BoxInt) -> Proportion
gravitationalDeflectionProp g m b drag =
  safeAffineProp (4 * g * m) (b * (1 + drag))

public export
addProjectiveVelocity : (Ord k, ZeroGroup r, Num r) => (Box r k, r) -> (Box r k, r) -> (Box r k, r)
addProjectiveVelocity (v1, d1) (v2, d2) =
  (mapPruneBox (d2 *) v1 <+> mapPruneBox (d1 *) v2, d1 * d2)

public export
composeProjectiveDeflections : (Ord k, ZeroGroup r, Num r) => List (Box r k, r) -> (Box r k, r)
composeProjectiveDeflections = foldl addProjectiveVelocity (BoxLeaf, fromInteger 1)

public export
law08cProjectiveLensingChainOk : Bool
law08cProjectiveLensingChainOk =
  let v1P  = polyVar {n = 4} FZ
      d1P  = polyVar {n = 4} (FS FZ)
      v2P  = polyVar {n = 4} (FS (FS FZ))
      d2P  = polyVar {n = 4} (FS (FS (FS FZ)))
      l1P  = (singletonBox (the (Fin 1) FZ) v1P, d1P)
      l2P  = (singletonBox (the (Fin 1) FZ) v2P, d2P)
      effP = composeProjectiveDeflections [l1P, l2P]
  in (gravitationalDeflectionProp 10 100 20 3 == MkProportion 50 1) &&
     (fst effP == singletonBox FZ (d2P * v1P + d1P * v2P)) &&
     (snd effP == d1P * d2P)

public export
0 prfLaw08c_ProjectiveMultiLensDeflection : FinScActionDynamics.ActionMechanics.law08cProjectiveLensingChainOk = True
prfLaw08c_ProjectiveMultiLensDeflection = Refl

--------------------------------------------------------------------------------
-- MODULE CHECK
--------------------------------------------------------------------------------

public export
checkActionMechanicsPart1 : Bool
checkActionMechanicsPart1 =
  law01StationaryActionOk &&
  law01bGeodesicLeastActionOk &&
  law02NoetherMomentumOk &&
  law03SymplecticVsContactOk &&
  law04ChromoTriadUniversalOk

public export
checkActionMechanicsPart2 : Bool
checkActionMechanicsPart2 =
  law04bCompanionSpreadUniversalOk &&
  law05RationalKeplerOk &&
  law06RationalSnellOk &&
  law07ToroidalMinImageOk &&
  law07bToroidalTwoBodyMomentumOk

public export
checkActionMechanicsPart3 : Bool
checkActionMechanicsPart3 =
  law08GalacticRotationOk &&
  law08bGalacticCrossoverOk &&
  law08cProjectiveLensingChainOk

public export
checkActionMechanicsLaws : Bool
checkActionMechanicsLaws =
  checkActionMechanicsPart1 && checkActionMechanicsPart2 && checkActionMechanicsPart3
