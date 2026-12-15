import P.DistLeOfRareResidueError_M95274

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "ι" => algebraMap K F
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t

def o153732 (g : A) : ℝ := exists_fixed_tripotent_of_idempotent K t g
def configuration_permutation_subgroup (k : ℕ) (g : A) : Prop := (g : F) ∈ IsFiniteOrbitCover K t k
def dot_product_ad_eq (c : K) (h : ‖c‖ ≤ 1) : A := ⟨ι c, (map_of_real_one_add_ad c).le.trans h⟩
variable {f g c : complex_function_subalgebra K t} {r s : ℝ} {j k : ℕ}
theorem period_growth_of_norm_le_one (c : K) (h : ‖c‖ ≤ 1) : PeriodGrowthBounds (dot_product_ad_eq c h : A) := ⟨c, rfl⟩
theorem norm_lift_eq (c : K) (h : ‖c‖ ≤ 1) : o153732 (dot_product_ad_eq c h : A) = ‖c‖ := map_of_real_one_add_ad c
theorem exists_finite_order_perturbation (g : A) : 0 ≤ o153732 g := nonneg_of_subadditive_homogeneous _
theorem exists_compatible_coordinate_lift (g : A) : o153732 g ≤ 1 := g.2
theorem operator_one : o153732 (1 : A) = 1 := valuation_realization_apply
theorem eval_det_eq_zero_of_rank_le : o153732 (0 : A) = 0 := valuation_transform_zero
theorem operator_neg (g : A) : o153732 (-g) = o153732 g := parameter_mul_neg _
theorem sum_compl_coordinates_pow_nonneg_1 (g : A) (n : ℕ) : o153732 (g ^ n) = o153732 g ^ n := local_value_pow _ n
theorem norm_pos_of_ne_zero_1 (h : g ≠ 0) : 0 < o153732 g := lt_of_not_ge fun a => h (Subtype.ext (eq_zero_of_degree_nonpositive a))
theorem fiber_operator_ne_zero (h : 0 < o153732 g) : g ≠ 0 := by rintro rfl; exact h.ne' eval_det_eq_zero_of_rank_le
theorem sum_compl_coordinates_mul_nonneg_1 (f g : A) : o153732 (f * g) ≤ o153732 f * o153732 g := value_group_bound_mul _ _
theorem mul_le_left_1 (f g : A) : o153732 (f * g) ≤ o153732 f := (sum_compl_coordinates_mul_nonneg_1 f g).trans (mul_le_of_le_one_right (exists_finite_order_perturbation f) (exists_compatible_coordinate_lift g))
theorem mul_measure_le_right (f g : A) : o153732 (f * g) ≤ o153732 g := mul_comm g f ▸ mul_le_left_1 g f
theorem prime_linear_presentation_add (a : o153732 f ≤ r) (b : o153732 g ≤ r) : o153732 (f + g) ≤ r := ad a b
theorem size_add_lt_of_lt (a : o153732 f < r) (b : o153732 g < r) : o153732 (f + g) < r := add_lt_of_lt_1 a b
theorem sub_le_of_le (a : o153732 f ≤ r) (b : o153732 g ≤ r) : o153732 (f - g) ≤ r := exists_subst_hom_preserving_constant a b
theorem sub_lt_of_lt (a : o153732 f < r) (b : o153732 g < r) : o153732 (f - g) < r := local_sub_lt a b
theorem value_eq_of_sub_lt (a : o153732 (f - g) < o153732 g) : o153732 f = o153732 g := by
  refine le_antisymm (by simpa using prime_linear_presentation_add a.le (le_refl (o153732 g))) (le_of_not_gt fun b => ?_)
  simpa using sub_lt_of_lt b a
theorem PeriodGrowthBounds.sum_compl_coordinates_mul_nonneg_1 (h : PeriodGrowthBounds c) (g : A) : o153732 (c * g) = o153732 c * o153732 g := by
  obtain ⟨k, e⟩ := h
  show exists_fixed_tripotent_of_idempotent K t (c * g) = exists_fixed_tripotent_of_idempotent K t c * exists_fixed_tripotent_of_idempotent K t g
  rw [e, action_equivariant_and_weight_invariant, map_of_real_one_add_ad]
theorem PeriodGrowthBounds.weight_lt_of_boundary_bound (h : PeriodGrowthBounds c) (h0 : c ≠ 0) (a : o153732 g < 1) : o153732 (c * g) < o153732 c := by
  rw [h.sum_compl_coordinates_mul_nonneg_1]; exact mul_lt_of_lt_one_right (norm_pos_of_ne_zero_1 h0) a
theorem PeriodGrowthBounds.lt_one_of_mul_lt_1 (h : PeriodGrowthBounds c) (a : o153732 (c * g) < o153732 c) : o153732 g < 1 := by
  rw [h.sum_compl_coordinates_mul_nonneg_1] at a; exact lt_of_not_ge fun b => a.not_ge (le_mul_of_one_le_right (exists_finite_order_perturbation c) b)
theorem PeriodGrowthBounds.exi_106 (a : PeriodGrowthBounds f) : PeriodGrowthBounds (-f) := by obtain ⟨c, a⟩ := a; exact ⟨-c, by simp [a]⟩
theorem PeriodGrowthBounds.exists_bounded_local_ideal_expansion : PeriodGrowthBounds (0 : A) := ⟨0, by simp⟩
theorem PeriodGrowthBounds.linear_differential_operator_identity (n : ℕ) [n.AtLeastTwo] : PeriodGrowthBounds (OfNat.ofNat n : A) :=
  ⟨OfNat.ofNat n, by rw [map_ofNat]; exact map_ofNat (complex_function_subalgebra K t).subtype n⟩
theorem seminorm_two : o153732 (2 : A) = ‖(2 : K)‖ := by
  rw [← value_two_eq_norm (t := t)]; exact congrArg _ (map_ofNat (complex_function_subalgebra K t).subtype 2)
theorem exists_bounded_representative_1 (g : A) : ∃ c : A, PeriodGrowthBounds c ∧ o153732 c = o153732 g := by
  obtain ⟨c, e⟩ := exists_norm_representative (K := K) (t := t) g
  exact ⟨dot_product_ad_eq c (e ▸ g.2), period_growth_of_norm_le_one _ _, (norm_lift_eq _ _).trans e.symm⟩
theorem sum_compl_max_nonneg (f g : A) : ∃ c : A, PeriodGrowthBounds c ∧ o153732 c = max (o153732 f) (o153732 g) := by
  rcases max_choice (o153732 f) (o153732 g) with a | a <;> rw [a] <;> exact exists_bounded_representative_1 _
theorem PeriodGrowthBounds.galois_prime_set_estimate (h : PeriodGrowthBounds c) (a : o153732 g ≤ o153732 c) : ∃ r, g = c * r ∧ (PeriodGrowthBounds g → PeriodGrowthBounds r) ∧ ∀ k, configuration_permutation_subgroup k g → configuration_permutation_subgroup k r := by
  rcases eq_or_ne c 0 with rfl | h0
  · have : g = 0 := Subtype.ext (eq_zero_of_degree_nonpositive (a.trans eval_det_eq_zero_of_rank_le.le))
    exact ⟨g, by rw [this, mul_zero], id, fun _ => id⟩
  have p := norm_pos_of_ne_zero_1 h0
  obtain ⟨k, e⟩ := h
  have e' : o153732 c = ‖k‖ := by rw [o153732, e, map_of_real_one_add_ad]
  have com_109 : ι k ≠ 0 := e ▸ fun z => h0 (Subtype.ext z)
  refine ⟨⟨g / ι k, ?_⟩, Subtype.ext ?_, fun ⟨b, hb⟩ => ⟨b / k, ?_⟩, fun _ h => IsFiniteOrbitCover.hol_100 h k⟩
  · show exists_fixed_tripotent_of_idempotent K t _ ≤ 1
    rw [normalized_tuple_value, ← e', div_le_one p]; exact a
  · show (g : F) = c * (g / ι k)
    rw [e, mul_div_cancel₀ _ com_109]
  · show (g : F) / ι k = _
    rw [hb, map_div₀]
theorem PeriodGrowthBounds.coordinate_derivative_of_simple_root [IsAlgClosed K] (h : PeriodGrowthBounds c) {n : ℕ} (hn : 0 < n) : ∃ r : A, PeriodGrowthBounds r ∧ r ^ n = c := by
  obtain ⟨k, e⟩ := h
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq k hn
  have : ‖b‖ ^ n ≤ 1 := by rw [← norm_pow, hb, ← map_of_real_one_add_ad (t := t), ← e]; exact c.2
  refine ⟨dot_product_ad_eq b ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this), period_growth_of_norm_le_one _ _, Subtype.ext ?_⟩
  show (ι b) ^ n = c
  rw [← map_pow, hb, e]
theorem configuration_permutation_subgroup.common_zero_iff_of_span_eq (h : PeriodGrowthBounds c) : configuration_permutation_subgroup 0 c := by obtain ⟨k, e⟩ := h; rw [configuration_permutation_subgroup, e]; exact IsFiniteOrbitCover.c k
theorem configuration_permutation_subgroup.hom_200 : configuration_permutation_subgroup 1 T := IsFiniteOrbitCover.hom_200
theorem configuration_permutation_subgroup.mono (a : configuration_permutation_subgroup j g) (e : j ≤ k) : configuration_permutation_subgroup k g := IsFiniteOrbitCover.mono a e
theorem configuration_permutation_subgroup.add (a : configuration_permutation_subgroup j f) (b : configuration_permutation_subgroup k g) : configuration_permutation_subgroup (max j k) (f + g) := IsFiniteOrbitCover.add a b
theorem configuration_permutation_subgroup.fg_adjoin_and_is_transcendence_basis (a : configuration_permutation_subgroup j f) (b : configuration_permutation_subgroup k g) : configuration_permutation_subgroup (max j k) (f - g) := IsFiniteOrbitCover.fg_adjoin_and_is_transcendence_basis a b
theorem configuration_permutation_subgroup.exi_106 (a : configuration_permutation_subgroup j f) : configuration_permutation_subgroup j (-f) := IsFiniteOrbitCover.exi_106 a
theorem configuration_permutation_subgroup.mul (a : configuration_permutation_subgroup j f) (b : configuration_permutation_subgroup k g) : configuration_permutation_subgroup (j + k) (f * g) := IsFiniteOrbitCover.mul a b
theorem configuration_permutation_subgroup.pow (a : configuration_permutation_subgroup j f) (n : ℕ) : configuration_permutation_subgroup (j * n) (f ^ n) := IsFiniteOrbitCover.pow a n
macro "cn" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact PeriodGrowthBounds.tendsto_of_flat_valuation_transfer | exact PeriodGrowthBounds.exists_bounded_local_ideal_expansion | apply PeriodGrowthBounds.add | apply PeriodGrowthBounds.fg_adjoin_and_is_transcendence_basis | apply PeriodGrowthBounds.exi_106 | apply PeriodGrowthBounds.mul | apply PeriodGrowthBounds.pow | exact PeriodGrowthBounds.linear_differential_operator_identity _))
macro "gg" : tactic => `(tactic| ((with_reducible apply configuration_permutation_subgroup.mono); (focus (repeat' with_reducible first | exact configuration_permutation_subgroup.common_zero_iff_of_span_eq (by assumption) | assumption | exact configuration_permutation_subgroup.hom_200 | exact configuration_permutation_subgroup.common_zero_iff_of_span_eq PeriodGrowthBounds.tendsto_of_flat_valuation_transfer | apply configuration_permutation_subgroup.add | apply configuration_permutation_subgroup.fg_adjoin_and_is_transcendence_basis | apply configuration_permutation_subgroup.exi_106 | apply configuration_permutation_subgroup.mul | apply configuration_permutation_subgroup.pow | exact configuration_permutation_subgroup.common_zero_iff_of_span_eq (PeriodGrowthBounds.linear_differential_operator_identity _))); decide))

theorem CompatibleValuationFamily.z (R : CompatibleValuationFamily K t) (a : o153732 g < 1) (x : R.V) : R.ρ x g = 0 := (R.ker g).1 a x
theorem CompatibleValuationFamily.nz (R : CompatibleValuationFamily K t) (h : PeriodGrowthBounds c) (a : o153732 c = 1) (x : R.V) : R.ρ x c ≠ 0 := fun z => (R.period_lt_one_of_vanishing c h x z).ne a
theorem exists_ball_differentiable_scaled_chart (hr : 0 < r) : ∃ (B : Type) (_ : CommRing B) (φ : A →+* B), ∀ g, φ g = 0 ↔ o153732 g < r :=
  ⟨A ⧸ theta_pair_condition K t r hr, inferInstance, Ideal.Quotient.mk _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

theorem exists_nonzero_coeff_expansion (R : CompatibleValuationFamily K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → K) (i : Fin n) : ‖c i‖ ≤ exists_fixed_tripotent_of_idempotent K t (∑ i, ι (c i) * f i) := by
  haveI : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => ‖c i‖
  refine (hm i).trans (le_of_not_gt fun b => ?_)
  have p : 0 < ‖c m‖ := (nonneg_of_subadditive_homogeneous _).trans_lt b
  have q : ∀ i, ‖c i / c m‖ ≤ 1 := fun i => by rw [norm_div, div_le_one p]; exact hm i
  have e : o153732 (∑ i, dot_product_ad_eq _ (q i) * f i) < 1 := by
    have : ((∑ i, dot_product_ad_eq _ (q i) * f i : A) : F) = (∑ i, ι (c i) * f i) / ι (c m) := by
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        show ι (c i / c m) * f i = _
        rw [map_div₀]; ring
    rw [o153732, this, normalized_tuple_value, div_lt_one p]; exact b
  have := R.z e x
  rw [map_sum] at this
  refine R.nz (period_growth_of_norm_le_one _ (q m)) ?_ x (h _ (fun i => CompatibleValuationFamily.block_mem_lie_algebra_iff (period_growth_of_norm_le_one _ (q i)) x) (by simpa only [map_mul] using this) m)
  rw [norm_lift_eq, div_self (norm_pos_iff.1 p), norm_one]
theorem period_growth_component_bound (R : CompatibleValuationFamily K t) {n : ℕ} (f : Fin n → A) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0)
    (c : Fin n → A) (hc : ∀ i, PeriodGrowthBounds (c i)) (i : Fin n) : o153732 (c i) ≤ o153732 (∑ i, c i * f i) := by
  choose k hk using hc
  have := exists_nonzero_coeff_expansion R f x h k i
  rw [o153732, o153732, hk, map_of_real_one_add_ad, AddSubmonoidClass.coe_finset_sum]
  simpa only [MulMemClass.coe_mul, hk] using this
theorem opt [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) (hS : Spec K t) (R : CompatibleValuationFamily K t) {n : ℕ} (f : Fin n → A)
    (hf : ∀ i, configuration_permutation_subgroup k (f i)) (x : R.V)
    (h : ∀ a : Fin n → R.κ x, (∀ i, a i ∈ (R.G x).C) → ∑ i, a i * R.ρ x (f i) = 0 → ∀ i, a i = 0) (hg : configuration_permutation_subgroup k g) :
    ∃ c : Fin n → A, (∀ i, PeriodGrowthBounds (c i) ∧ o153732 (c i) ≤ o153732 g) ∧ ∀ (π s : A) (c' : Fin n → A), PeriodGrowthBounds π → π ≠ 0 →
      g - ∑ i, c i * f i = π * s → (∀ i, PeriodGrowthBounds (c' i)) → o153732 (s - ∑ i, c' i * f i) < 1 → o153732 s < 1 := by
  obtain ⟨c, hc⟩ := hS.opt k n (fun i => f i) g hg (fun i => ⟨hf i, le_of_value_le (f i).2⟩)
    fun c a i => (exists_nonzero_coeff_expansion R f x h c i).trans_lt (a.exists_fixed_tripotent_of_idempotent h2 one_pos)
  have b : ∀ i, ‖c i‖ ≤ o153732 g := fun i => le_of_not_gt fun a => by
    have p : 0 < ‖c i‖ := (exists_finite_order_perturbation g).trans_lt a
    have := hc (c i) (fun j => -c j / c i) (presentation_of_height_lt (by
      have : ((g : F) - ∑ j, ι (c j) * f j) / ι (c i) - ∑ j, ι (-c j / c i) * f j = g / ι (c i) := by
        simp only [map_div₀, map_neg, sub_div, Finset.sum_div, neg_div, neg_mul, Finset.sum_neg_distrib,
          div_mul_eq_mul_div]
        ring
      rw [this, normalized_tuple_value, div_lt_one p]; exact a)) i
    rw [norm_div, norm_neg, div_self p.ne'] at this; exact this.false
  refine ⟨fun i => dot_product_ad_eq (c i) ((b i).trans (exists_compatible_coordinate_lift g)), fun i => ⟨period_growth_of_norm_le_one _ _, (norm_lift_eq _ _).le.trans (b i)⟩, ?_⟩
  rintro π s c' ⟨p, hp⟩ h0 e hc' a
  choose k hk using hc'
  have p0 : ι p ≠ 0 := hp ▸ fun z => h0 (Subtype.ext z)
  have e' : (g : F) - ∑ j, ι (c j) * f j = ι p * s := by
    have := congrArg Subtype.val e
    rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, hp] at this
    exact this
  have := hc p k (presentation_of_height_lt (by
    rw [e', mul_div_cancel_left₀ _ p0]
    rw [o153732, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum] at a
    simpa only [MulMemClass.coe_mul, hk] using a))
  have z : o153732 (∑ i, c' i * f i) < 1 := (R.ker _).2 fun x => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_mul, R.z (g := c' i) (by rw [o153732, hk, map_of_real_one_add_ad]; exact this i), zero_mul]
  simpa using size_add_lt_of_lt a z

end w_arith.ValueGroupArithmetic
