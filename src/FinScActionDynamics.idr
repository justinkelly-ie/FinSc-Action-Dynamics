module FinScActionDynamics

import public FinScPhysics
import public FinScActionDynamics.ActionMechanics
import public FinScActionDynamics.ElectromagnetismAndWaves
import public FinScActionDynamics.ThermodynamicsAndInfo
import public FinScActionDynamics.QuantumAndSpin
import public FinScActionDynamics.CondensedAndLattice
import public FinScActionDynamics.ParticleAndNuclear
import public FinScActionDynamics.GravityAndCosmology
import public FinScActionDynamics.EmpiricalCatalog

%default total

public export
checkLawsPart1 : Bool
checkLawsPart1 =
  checkActionMechanicsLaws &&
  checkElectromagnetismWaveLaws &&
  checkThermodynamicsInfoLaws &&
  checkQuantumSpinLaws

public export
checkLawsPart2 : Bool
checkLawsPart2 =
  checkCondensedLatticeLaws &&
  checkParticleNuclearLaws &&
  checkGravityCosmologyLaws &&
  checkEmpiricalCatalog

||| Runs the complete 70-law and empirical benchmark verification check.
public export
checkAllPhysicsLaws : Bool
checkAllPhysicsLaws = checkLawsPart1 && checkLawsPart2
