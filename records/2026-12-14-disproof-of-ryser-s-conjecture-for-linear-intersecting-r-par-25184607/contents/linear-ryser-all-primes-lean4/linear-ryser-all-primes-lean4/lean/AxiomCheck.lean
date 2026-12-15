import LinearRyser

-- Exhaustive `#print axioms` audit for every exported headline theorem in LinearRyser.
-- Expected output: EVERY theorem depends ONLY on standard Lean axioms
-- (`propext`, `Classical.choice`, `Quot.sound` — or a subset thereof).

-- Definitions
#print axioms LinearRyser.linearIntersecting_iff

-- PowerGadget
#print axioms LinearRyser.power_bijective
#print axioms LinearRyser.powerMap_bijective
#print axioms LinearRyser.powerShape_inter_linePoints_card_le
#print axioms LinearRyser.powerShape_ne_linePoints
#print axioms LinearRyser.exists_threshold_goodPowerGadget

-- PowerConfiguration
#print axioms LinearRyser.placedPowerHypergraph_linear
#print axioms LinearRyser.placedPowerHypergraph_intersecting
#print axioms LinearRyser.placedPowerHypergraph_linearIntersecting
#print axioms LinearRyser.not_isCover_actual_power_group_configuration
#print axioms LinearRyser.linearExplicitFailureAt_of_goodAmbientPool_power

-- ClusterDuality
#print axioms LinearRyser.isClusterColoring_iff_noInducedP3
#print axioms LinearRyser.isMonoClique_of_inSameMonoComponent
#print axioms LinearRyser.isMonoClique_iff_inSameMonoComponent
#print axioms LinearRyser.clusterCliqueCoverFailureAt_of_linearExplicitFailureAt
#print axioms LinearRyser.linearExplicitFailureAt_of_clusterCliqueCoverFailureAt
#print axioms LinearRyser.linearExplicitFailureAt_iff_clusterCliqueCoverFailureAt

-- CubicObstruction
#print axioms LinearRyser.three_dvd_pow_sub_one_of_mod_three_eq_one
#print axioms LinearRyser.exists_nontrivial_cube_root
#print axioms LinearRyser.not_injective_cube_of_three_dvd_card_sub_one
#print axioms LinearRyser.placedCubicHypergraph_inter_card_ge_field
#print axioms LinearRyser.placedCubicHypergraph_not_linear_of_cubeRoot

-- MainTheorems
#print axioms LinearRyser.linearEventualPowerOddPrimePowers
#print axioms LinearRyser.coprime_prime_pow_sub_one
#print axioms LinearRyser.linearEventualAllPrimes
#print axioms LinearRyser.linearInfiniteRanks_for_every_prime
#print axioms LinearRyser.linearEventualOddPrimePowers_cubic
#print axioms LinearRyser.linearEventualOddFailures_and_infinite
#print axioms LinearRyser.linearEventualModFiveNonOnePrimes
#print axioms LinearRyser.linearEventualAllNonOneMod3Primes
#print axioms LinearRyser.linearEventualPowersOfTwo
#print axioms LinearRyser.linearEventualPowersOfThree
#print axioms LinearRyser.linearEventualPowersOfSeven
#print axioms LinearRyser.clusterCliqueCover_allPrimes
#print axioms LinearRyser.clusterCliqueCover_infinite
