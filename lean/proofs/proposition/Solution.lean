import Target
import LimitBridge

theorem wishpool_solution : wishpool_target_prop :=
  PartitionParity.nonperiodic_of_reciprocal_identity PartitionParity.cCoeff_mod_two_reciprocal
