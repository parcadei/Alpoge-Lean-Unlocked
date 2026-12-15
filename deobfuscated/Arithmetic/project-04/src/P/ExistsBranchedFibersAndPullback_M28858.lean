module
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.SumCharacterMap_M52599

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W}
namespace DerivationEmbeddingInvariance
variable (S : DerivationEmbeddingInvariance D)

def exists_branched_fibers_and_pullback (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : ReductionCompatible W n := fun E =>
  prime_power_fiber_scaling_finset_sum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

theorem eq_zero_of_vanishes_on_real (γ : ℝ → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) : S.exists_branched_fibers_and_pullback γ n 0 E = 0 :=
  finset_sum_character_eq_zero fun _ _ => MetricCone.nnreal_zero_smul _

theorem fiber_pullback_smul (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : characteristic_locus → ZMod (p ^ n)) :
    S.exists_branched_fibers_and_pullback γ n (t • a) E = t • S.exists_branched_fibers_and_pullback γ n a E := by
  rw [exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, smul_finset_sum_character]
  exact finset_sum_character_congr_1 fun j _ => mul_smul _ _ _

theorem cone_of_inseparable_residue_comparison (hγ : InseparableResidueComparison p γ) {j : ℕ} (hj : j ≤ n) (E : characteristic_locus → ZMod (p ^ n)) : Cone (S.exists_finite_bihomogeneous_relations n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem weight_bound_of_coeff_filtration (hγ : InseparableResidueComparison p γ) (t : ℝ≥0) (j : Fin n) (E : characteristic_locus → ZMod (p ^ n)) :
    Cone (S.exists_finite_bihomogeneous_relations n E) (t • S.G γ n (j + 1) E) := .smul t (S.cone_of_inseparable_residue_comparison hγ j.2 E)

theorem smul_differential_mem_top (E : characteristic_locus → ZMod (p ^ n)) : Cone (S.exists_finite_bihomogeneous_relations n E) (witt_lift_matrix_condition W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem shifted_point_mem_ball (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a : Fin n → ℝ≥0) : Cone (S.exists_finite_bihomogeneous_relations n E) (S.exists_branched_fibers_and_pullback γ n a E) :=
  (S.cone_additive_and_bounded hE).1.finset_sum_mem_cone fun j _ => S.weight_bound_of_coeff_filtration hγ (a j) j E

theorem pullback_preserves_addition (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a b : Fin n → ℝ≥0) :
    S.exists_branched_fibers_and_pullback γ n (a + b) E = S.exists_branched_fibers_and_pullback γ n a E ⊞₂ S.exists_branched_fibers_and_pullback γ n b E := by
  rw [exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, ← (S.cone_additive_and_bounded hE).1.pair_finset_sum (fun j _ => S.weight_bound_of_coeff_filtration hγ (a j) j E)
    fun j _ => S.weight_bound_of_coeff_filtration hγ (b j) j E]
  exact finset_sum_character_congr_1 fun j _ => (smul_add_smul_same _ _ _).symm

theorem pullback_of_single_support (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.exists_branched_fibers_and_pullback γ n a E = a j • S.G γ n (j + 1) E :=
  (S.cone_additive_and_bounded hE).1.sum_character_eq_single (Finset.mem_univ j) (S.weight_bound_of_coeff_filtration hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, MetricCone.nnreal_zero_smul]

theorem prime_pairing_eq_double_sum (hγ : InseparableResidueComparison p γ) (hγ' : InseparableResidueComparison p γ') (hE : siegel_uniformization_1 E) (a b : Fin n → ℝ≥0) :
    matrix_family_bilinear_form (S.exists_branched_fibers_and_pullback γ n a E) (S.exists_branched_fibers_and_pullback γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * pri_101 p γ γ') * b j' := by
  rw [exists_branched_fibers_and_pullback, exists_branched_fibers_and_pullback, (S.cone_additive_and_bounded hE).1.exists_compatible_parameter_fibers (fun j _ => S.weight_bound_of_coeff_filtration hγ (a j) j E)
    fun j _ => S.weight_bound_of_coeff_filtration hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem profile_integral_eq_diagonal (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a : Fin n → ℝ≥0) :
    matrix_family_bilinear_form (S.exists_branched_fibers_and_pullback γ n a E) (witt_lift_matrix_condition W E) = number_field_zeta_condition.paired_integrals_eq_diagonal n (prime_profile_value p γ) a := by
  rw [matrix_family_pairing_comm, exists_branched_fibers_and_pullback, (S.cone_additive_and_bounded hE).1.sum_bilinear_form_le (S.smul_differential_mem_top E) fun j _ => S.weight_bound_of_coeff_filtration hγ (a j) j E, number_field_zeta_condition.paired_integrals_eq_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrix_family_bilinear_form_smul_right, S.pairing_eq_index_mul hγ j.2 hE]
  push_cast
  ring

theorem equivariant_branched_fibers (hγ : InseparableResidueComparison p γ) (a : Fin n → ℝ≥0) : EquivariantFiltrationAssignment (S.exists_branched_fibers_and_pullback γ n a) where
  eqv g E hE := by
    rw [exists_branched_fibers_and_pullback, smul_finset_sum_character_1]
    exact finset_sum_character_congr_1 fun j _ => by rw [smul_comm, (S.equivariant_filtration_of_le hγ j.2).eqv g E hE]
  preserved_under_nonneg_shift E hE := ((S.cone_additive_and_bounded hE).2 _ (S.shifted_point_mem_ball hγ hE a)).1

theorem profile_scalar_invariant (hγ : InseparableResidueComparison p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : siegel_uniformization_1 E) :
    S.exists_branched_fibers_and_pullback γ n a (fun ω => β * E ω) = S.exists_branched_fibers_and_pullback γ n a E :=
  finset_sum_character_congr_1 fun j _ => by rw [S.unit_mul_invariant hγ j.2 β hE]

private theorem cone_sum_compatibility {E E' : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 (exi_114 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.exists_finite_bihomogeneous_relations n E) x) (hx' : Cone (S.exists_finite_bihomogeneous_relations n E) x') (hy : Cone (S.exists_finite_bihomogeneous_relations n E') y)
    (hy' : Cone (S.exists_finite_bihomogeneous_relations n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  have sub := (S.cone_additive_and_bounded h₁).2
  have sub' := (S.cone_additive_and_bounded h₂).2
  exact (polar_cone_of_indep ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem homogeneous_circuit_transfer (hγ : InseparableResidueComparison p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b)) (s' : PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n a') (S.exists_branched_fibers_and_pullback γ n b')) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n (a + a')) (S.exists_branched_fibers_and_pullback γ n (b + b')) := fun E E' hE => by
  have hle_121 := PrimeResidueMeasures.uniformization_shear_1 hE χ
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 hle_121).1
  have m := fun {E : characteristic_locus → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) => S.shifted_point_mem_ball hγ hE
  rw [S.pullback_preserves_addition hγ h₃, S.pullback_preserves_addition hγ h₁, S.pullback_preserves_addition hγ h₂, S.cone_sum_compatibility hle_121 (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.cone_sum_compatibility hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem pullback_comparison (hγ : InseparableResidueComparison p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, number_field_zeta_condition.norm_kronecker_eq_mul a m ≤ number_field_zeta_condition.norm_kronecker_eq_mul b m) :
    PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n a) (S.exists_branched_fibers_and_pullback γ n b) := by
  have single : ∀ (j : Fin n) t E, siegel_uniformization_1 E →
      S.exists_branched_fibers_and_pullback γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.pullback_of_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine PrimeResidueMeasures.coordinate_pair_induction (ι := Unit) 0
    (P := fun A B => PrimeResidueMeasures.HomogeneousMonomialCircuit χ (S.exists_branched_fibers_and_pullback γ n fun k => A ((), k)) (S.exists_branched_fibers_and_pullback γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.homogeneous_circuit_transfer hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.eq_zero_of_vanishes_on_real γ _).trans (S.eq_zero_of_vanishes_on_real γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem pullback_scaled_sum_comparison (hγ : InseparableResidueComparison p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.exists_branched_fibers_and_pullback γ n a) fun E => (lam * ∑ j, a j) • witt_lift_matrix_condition W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [exists_branched_fibers_and_pullback]
  | succ m =>
    have top : PrimeResidueMeasures.HomogeneousMonomialCircuit 1 (S.exists_branched_fibers_and_pullback γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.pullback_comparison hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.pullback_of_single_support hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have equivariant_filtration_assignment_of_approx := S.equivariant_filtration_of_le hγ (le_refl (m + 1))
    have mid : EquivariantFiltrationAssignment fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, equivariant_filtration_assignment_of_approx.eqv g E hE], fun E hE => (equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift E hE).smul _⟩
    have last := (S.le_smul_of_weight_le hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (PrimeResidueMeasures.monomial_circuit_one_iff_le.1 top).trans (S.equivariant_branched_fibers hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, valuation_assignment_equivariant g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem measurable_bounded_low (hγ : InseparableResidueComparison p γ) (j i : ℕ) : measurable_bounded_on_fundamental_interval p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, PrimeResidueMeasures.measurable_bounded_zero]

include S in
private theorem window_pairing_eq_sum_integrals (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) {j j' : ℕ} (hj : j ≤ n) :
    matrix_family_bilinear_form (residue_profile_mem D n (low γ j) E) (residue_profile_mem D n (low γ j') E) = (min j j' : ℕ) * pri_101 p γ γ := by
  rw [(residue_profile_add_smul (measurable_bounded_low hγ j) (measurable_bounded_low hγ j') 1 hE).2.2, D.measure_eq_real_line (le_trans (by norm_num) S.meromorphic_data),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => pri_101 p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', pri_101]]
  simp

theorem residue_profile_matrix_pairing (hγ : InseparableResidueComparison p γ) (hE : siegel_uniformization_1 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bounded_on_fundamental_interval p (δ i)) ∧ SquareCornerBounds (invariant_form_matrix W n E) (S.exists_branched_fibers_and_pullback γ n a E) (residue_profile_mem D n δ E) := by
  obtain ⟨E', -, ind⟩ := exists_independent_subset_rank_bound Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.periodic_relation_of_coefficients ind.symm
  obtain ⟨adj_100, -, -, the_104, -⟩ := compatible_pair_and_cone_bounds (D := D) hE hB
  have G : CompatiblePairingCone (invariant_form_matrix W n E) (filtered_generator_reduction W n B E) (PrimeResidueMeasures.residue_lift_set D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = residue_profile_mem D n (low γ j) E := by
    refine ⟨adj_100, PrimeResidueMeasures.residue_lift_pairing_cone hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact the_104 δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, measurable_bounded_low hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.square_corner_bounds_of_inseparable hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.window_pairing_eq_sum_integrals hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.exists_branched_fibers_and_pullback γ n a E) _ :=
    Span.prime_power_fiber_scaling_finset_sum fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = residue_profile_mem D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.matrix_image_mem span
  exact ⟨δ, hδ, e ▸ G.corner_bounds_of_span span⟩

end DerivationEmbeddingInvariance
end Ari_102.Pri_101
