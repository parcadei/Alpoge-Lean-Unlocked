import P.ExistsIndependentDescent_M62907
import P.IsTranscendenceBasisSumElim_M23407

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.block_matrix_data
open finite_scale_index.weighted_degree_sequence_condition.IntegralPlaces Filter Topology
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] (K : Subfield C) {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] C]
  (hj : ∀ c, algebraMap ℚ_[p] C c ∈ K)
def iterated_derivation_1 : LocalMatrixApproximation p where
  Λ := C
  G := BoundedCentralizerWitness K
  a := ⟨⟨fun g => AlgEquiv.ofRingEquiv (f := g.1) fun c => g.2.2 _ (hj c), rfl⟩, fun _ _ => rfl⟩
  χ := exi_103 K p
  𝒪 := NumberFieldGenerationBounds K
theorem residue_approximation_of_discrete_norm [IsAlgClosed C] [CharZero C] (odd : 2 < p) (lt : ‖(p : C)‖ < 1) (W : Subring C) (hW : ∀ a ∈ W, a ∈ K ∧ ‖a‖ ≤ 1)
    (hK : ∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1)
    (den : ∀ (a : C) (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ ‖a - b‖ < ε)
    (g1 : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∃ τ : BoundedCentralizerWitness K, ∀ a, IsAlgebraic K a → τ.1 a = σ a)
    (g2 : ∀ z : ℤ_[p]ˣ, ∃ g : BoundedCentralizerWitness K, ∀ (i : ℕ) (ζ : C), ζ ^ p ^ i = 1 → g.1 ζ = ζ ^ z.1.appr i)
    (lift_compatibility_of_intertwining : ∀ (j : ℕ) (ζ : C), ζ ^ p ^ j = 1 → ∀ x ∈ Subfield.closure (insert ζ K), ‖x‖ ≤ 1 → x ∈ Subring.closure (insert ζ W)) :
    ∃ (ζ : ℕ → C) (A : Subalgebra ℚ_[p] C), (iterated_derivation_1 K hj).PadicIsometricAction ζ A ∧ ∀ x : C, x ∈ A → IsAlgebraic K x := by
  obtain ⟨ζ, hζ⟩ := tower_1 C p
  have mem_level_three_of_related : ∀ a ∈ K, a ∈ algebraicClosure K C := fun a h => IntermediateField.algebraMap_mem _ (⟨a, h⟩ : K)
  let A : Subalgebra ℚ_[p] C := ⟨(algebraicClosure K C).toSubsemiring, fun c => mem_level_three_of_related _ (hj c)⟩
  have map_tensor_action_1 : ∀ x : C, x ∈ A ↔ IsAlgebraic K x := fun _ => mem_algebraicClosure_iff
  have exi_145 : Dense (A : Set C) := Metric.dense_iff.2 fun a ε e => (den a ε e).imp fun b h =>
    ⟨mem_ball_iff_norm'.2 h.2, (map_tensor_action_1 b).2 h.1⟩
  have cont_diff_at_smul_fderiv_apply : ∀ y ∈ A, (∀ g : BoundedCentralizerWitness K, g.1 y ∈ A) ∧ ∃ N ∈ NumberFieldGenerationBounds K, ∀ g ∈ N, g.1 y = y := fun y hy =>
    ⟨fun g => (map_tensor_action_1 _).2 (((map_tensor_action_1 y).1 hy).algHom (BoundedCentralizerWitness.hypersurface_bound_of_jacobian g).toAlgHom), (exists_polynomial_action_on_eigenvectors {y} fun a ha => by
      rw [Finset.mem_singleton.1 ha]; exact (map_tensor_action_1 y).1 hy).imp fun N n => ⟨n.1, fun g hg => n.2 g hg y (Finset.mem_singleton_self _)⟩⟩
  refine ⟨ζ, A, ⟨odd, fun g => g.2.1, fun N h => ?_, norm_character_sub_one_le, ⟨exi_145, cont_diff_at_smul_fderiv_apply⟩,
    fun N h => is_transcendence_basis_sum_elim lt (fun a ha => ⟨hK a ha, fun a1 => ?_⟩)
      (fun σ s a ha => (g1 σ s).elim fun τ t => (congrArg norm (t a ha)).symm.trans (τ.2.1 a)) h,
    ⟨IsPrimitiveRoot.one_right_iff.1 (hζ 0).1, ?_, fun j => ⟨(hζ j).2, ((hζ j).1.isOfFinOrder (pow_pos hp.1.pos j).ne').norm_eq_one.le,
      fun g => galois_action_on_roots_of_unity g j _ (hζ j).1.pow_eq_one⟩⟩, fun x hx fx x1 => ?_⟩, fun x => (map_tensor_action_1 x).1⟩
  · obtain ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := finite_index_and_refinement h
    exact ⟨n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, @exists_ball_subset_character_image p _ _ _ (exi_103 K p) (fun z => (g2 z).imp fun g e => indicator_difference g z e) N n1 power_growth_estimate_of_le_pow⟩
  · obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
    have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
    obtain ⟨b, exi_122, evr_100⟩ := res t t1
    have blm_100 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact functional_sub_le_of_replacement t1 evr_100.le
    refine ⟨b, exi_122, lt_of_le_of_lt ?_ evr_100⟩
    simpa using differential_family_estimate (Finset.range p) (fun _ => t) (norm_nonneg _) blm_100 fun _ => ⟨t1, le_rfl⟩
  · have := (hζ 1).1
    rw [pow_one] at this
    exact this.geom_sum_eq_zero hp.1.one_lt
  · obtain ⟨j, e⟩ := fixed_by_character_kernel g1 (fun j => (hζ j).1) ((map_tensor_action_1 x).1 hx) fx
    refine AddSubgroup.closure_mono ?_ (mem_add_closure_mul_root_powers W _ (lift_compatibility_of_intertwining j _ (hζ j).1.pow_eq_one x e x1))
    rintro _ ⟨c, c1, i, rfl⟩
    exact ⟨c, mem_level_three_of_related c (hW c c1).1, j, i, fun g _ => g.2.2 c (hW c c1).1, (hW c c1).2.trans (Nat.one_le_cast.2 hp.1.pos), rfl⟩
end

def SeparatingPolynomialData {p : ℕ} [Fact p.Prime] (_ : IntegralExtensions.bounded_lattice_pairs_of_mem p) : Type := ℂ
section
variable {p : ℕ} [Fact p.Prime] (u : IntegralExtensions.bounded_lattice_pairs_of_mem p)
instance : NormedField (SeparatingPolynomialData u) := u.v.ν.toNormedField
instance : IsUltrametricDist (SeparatingPolynomialData u) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm u.v.nonarchimedean_sum_le_one_mul
instance : IsAlgClosed (SeparatingPolynomialData u) := Complex.isAlgClosed
instance : CharZero (SeparatingPolynomialData u) := inferInstanceAs (CharZero ℂ)
instance : NormedAlgebra ℚ_[p] (SeparatingPolynomialData u) := { RingHom.toAlgebra (S := SeparatingPolynomialData u) u.j with
  norm_smul_le := fun c x => ((map_mul u.v.ν (u.j c) x).trans (congrArg (· * u.v.ν x) (u.hj c).2)).le }
instance : CompleteSpace (SeparatingPolynomialData u) := Metric.complete_of_cauchySeq_tendsto fun x hx =>
  (u.tendsto_of_completion_fixed x (((cauchySeq_iff_tendsto_dist_atTop_0.1 hx).comp (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp
    tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))).imp fun _ h => tendsto_iff_norm_sub_tendsto_zero.2 h.1
end

theorem exists_bounded_conjugate_fields : power_series_valuation_hypothesis := fun p _ u odd => by
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := exists_independent_descent p u
  obtain ⟨ζ, A, a, b⟩ := residue_approximation_of_discrete_norm (C := SeparatingPolynomialData u) u.K (fun c => (u.hj c).1) odd (valuation_eval_var_lt_one u) u.W (fun a => (u.hW a).1)
    (fun a ha h => (u.derivation_of_leibniz_1.1 a ha h).trans_eq u.v.hp.2.symm) u.derivation_of_leibniz_1.2 u.den
    (fun σ h => (g1 σ h).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩) (fun z => (g2 z).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩)
    fun j ζ e => (lift_compatibility_of_intertwining j ζ e).1
  exact ⟨iterated_derivation_1 (C := SeparatingPolynomialData u) u.K fun c => (u.hj c).1, RingEquiv.refl ℂ, (BoundedCentralizerWitness (C := SeparatingPolynomialData u) u.K).subtype, ζ, A,
    ⟨⟨inferInstanceAs (CompleteSpace (SeparatingPolynomialData u)), fun _ => rfl, fun _ => rfl⟩, ⟨Subtype.val_injective, Set.ext fun σ =>
      ⟨fun ⟨g, e⟩ => e ▸ ⟨g.2.1, g.2.2, fun _ e => (Finset.notMem_empty _ e).elim⟩, fun h => ⟨⟨σ, h.1, h.2.1⟩, rfl⟩⟩,
      fun g => ⟨galois_action_on_roots_of_unity (C := SeparatingPolynomialData u) g, fun _ => rfl⟩⟩,
      fun N ⟨c, c1, _, curve_point_vanishing_of_fiber_hypotheses⟩ => ⟨c, c1, fun g => (curve_point_vanishing_of_fiber_hypotheses g).trans ⟨fun h => ⟨g.2.1, g.2.2, h⟩, fun h => h.2.2⟩⟩,
      fun c c1 => (exists_polynomial_action_on_eigenvectors (C := SeparatingPolynomialData u) c c1).imp fun N n => ⟨n.1, fun g hg => ⟨g.2.1, g.2.2, n.2 g hg⟩⟩⟩, a, b⟩
theorem number_field_condition_of_arithmetic_valuation : valuation_condition_of_tower_and_prime := fun _ _ => exists_bounded_conjugate_fields

end finite_scale_index.PadicIntertwinerCompatibility.block_matrix_data
