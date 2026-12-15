import P.ExistsRingMapsWithNilpotentImages_M32420
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DifferentialGeneratingSystem
open Submodule MvPolynomial HeightGrowthBounds Filter
noncomputable section
variable {ν : NormalizedWeightCoordinates} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : HeightGrowthBounds ν Ω Y R} {i j a n e : ℕ} {g ρ : R}
  {p : ℕ} {C : R →+ R}
variable (S) in
def multiindex_coefficient (α : Fin ν.κ → ℕ) : R := ∏ i, algebraMap Y R (S.y i) ^ α i
theorem multiindex_coefficient_add (α β : Fin ν.κ → ℕ) : multiindex_coefficient S (α + β) = multiindex_coefficient S α * multiindex_coefficient S β := by simp only [multiindex_coefficient, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
theorem multiindex_coefficient_mem_pow (α : Fin ν.κ → ℕ) : multiindex_coefficient S α ∈ S.P ^ ∑ i, α i := prod_mem_both_filtrations fun i => pow_mem_pow _ (coordinate_mem_ideal i) _
structure CartierOperator (S : HeightGrowthBounds ν Ω Y R) (p : ℕ) (C : R →+ R) : Prop where
  pos : 0 < p
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ (c : Ω) α, (∀ i, α i < p) → C (c • multiindex_coefficient S α) ∈ (1 : Submodule Ω R) ∧ ((∃ i, α i + 1 ≠ p) → C (c • multiindex_coefficient S α) = 0)
  one : ∃ c : Ω, C (c • multiindex_coefficient S fun _ => p - 1) = 1
  tr : ∀ g, rin_100 Y (C g) = C (rin_100 Y g)
  tau : ∀ g, S.τ (C g) = C (S.τ g)
theorem cartier_operator_of_perfect_field (valuation_extension_condition_holds_3 : cartier_operator_data_existence) (homogeneous_relations_change_basis : bounded_splitting_with_affine_relations) (exists_maximal_ideal_of_valuation : iterate_continuity_condition) [CharP k p] [PerfectField k] (hp : p.Prime) (h : S.AffineRelationSystem k) (c : CartierOperatorData p S.z C) :
    CartierOperator S p C := by
  obtain ⟨⟨D₀, f₀⟩, ⟨D₁, f₁⟩, D, f, j, e⟩ := h.fr
  obtain ⟨C₀, c₀⟩ := valuation_extension_condition_holds_3 p k Ω _ _ _ hp f₀
  obtain ⟨C₁, c₁⟩ := valuation_extension_condition_holds_3 p k Y _ _ _ hp f₁
  obtain ⟨C', c', q⟩ := homogeneous_relations_change_basis p k R _ _ _ hp f C _ c j
  have := h.tow.1
  have := charP_of_injective_algebraMap (algebraMap k Y).injective p
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have m : ∀ (β : Fin ν.q → Fin p) (α : Fin ν.κ → Fin p), C ((∏ i, S.t i ^ (β i).1) • multiindex_coefficient S fun i => α i) =
      if (∀ i, (β i).1 + 1 = p) ∧ ∀ i, (α i).1 + 1 = p then 1 else 0 := fun β α => by
    simpa only [Fintype.prod_sum_type, Sum.forall, Sum.elim_inl, Sum.elim_inr, z, Function.comp_apply, multiindex_coefficient, Algebra.smul_def, map_prod,
      map_pow, IsScalarTower.algebraMap_apply Ω Y R] using c.mon (Sum.elim β α)
  have l : p - 1 < p := Nat.sub_lt hp.pos one_pos
  refine ⟨hp.pos, c.lin, fun a α b => ?_, ⟨_, (m (fun _ => ⟨_, l⟩) fun _ => ⟨_, l⟩).trans (if_pos ⟨fun _ => Nat.sub_add_cancel hp.pos,
    fun _ => Nat.sub_add_cancel hp.pos⟩)⟩, fun g => ?_, fun g => ?_⟩
  · obtain ⟨s, rfl⟩ := c₀.gen a
    have := fun β => m β fun i => ⟨_, b i⟩
    simp only [Finset.sum_smul, map_sum, mul_smul, Algebra.smul_def (s _ ^ p), map_pow, c.lin, this]
    exact ⟨sum_mem fun β _ => by split_ifs <;> simp, fun ⟨i, n⟩ => Finset.sum_eq_zero fun β _ => by
      rw [if_neg fun r => n (r.2 i), mul_zero]⟩
  · obtain ⟨a, b⟩ := exists_maximal_ideal_of_valuation p Y R _ (algebraMap Y R) _ C₁ C hp c₁ c
    rw [rin_100, rin_100, ← preimage_eq_trace, ← preimage_eq_trace, a, b]
  · rw [e, e, ← (exists_maximal_ideal_of_valuation p R R _ S.φ _ C C' hp c c').2, div_eq_of_eq_mul j ((congrArg C (div_mul_cancel₀ g j)).symm.trans (q _))]
namespace CartierOperator
variable (c : CartierOperator S p C)
include c
theorem exists_monic_division_degree_bound (a : Ω) (α) : C (a • multiindex_coefficient S α) = multiindex_coefficient S (fun i => α i / p) * C (a • multiindex_coefficient S fun i => α i % p) := by
  rw [← c.lin, mul_smul_comm]
  simp only [multiindex_coefficient, ← Finset.prod_pow, ← pow_mul, ← Finset.prod_mul_distrib, ← pow_add, Nat.div_add_mod']
theorem P (m : g ∈ S.P ^ j) (l : j + (ν.κ + 1) ≤ p * (i + (ν.κ + 1))) : C g ∈ S.P ^ i := by
  obtain ⟨Q, d, rfl⟩ := exists_polynomial_repr_of_mem_power m
  rw [aeval_def, eval₂_eq', map_sum]
  refine sum_mem fun α q => ?_
  rw [← Algebra.smul_def]
  refine (congrArg (· ∈ _) (c.exists_monic_division_degree_bound _ α)).mpr ?_
  obtain ⟨u, v⟩ := c.mon (Q.coeff α) (fun i => α i % p) fun i => Nat.mod_lt _ c.pos
  by_cases w : ∃ i, α i % p + 1 ≠ p
  · rw [v w, mul_zero]; exact zero_mem _
  refine mul_pow_submodule_mono ?_ ((mul_one (S.P ^ _)).le (mul_mem_mul (multiindex_coefficient_mem_pow _) u))
  have := Finset.sum_congr (s₁ := .univ) rfl fun i _ => (congrArg (· + 1) (Nat.div_add_mod (α i) p)).symm.trans
    (congrArg (p * (α i / p) + ·) (not_not.1 (not_exists.1 w i)))
  have t := ((Finsupp.sum_fintype α (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree q)).trans d
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at this
  exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_left (a := p) (by nlinarith))
theorem automorphy_factor_submodule (n a : ℕ) (g : R) : C (S.automorphy_factor_submodule n (a * p) g) = S.automorphy_factor_submodule n a (C g) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [HeightGrowthBounds.automorphy_factor_submodule, T, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← c.tau, pow_mul, c.lin, mul_right_comm a p, ih]
variable (h : S.AffineRelationSystem k)
include h
theorem addition_formula_derivatives (m : ρ ∈ S.V ^ i) (z : ρ ≠ 0) (l : ν.D * (i + 2 * ν.d) < p) : ∃ θ ∈ S.V ^ (ν.κ * (p - 1) + ν.D * (i + 2 * ν.d)),
    ∀ a : Ω, C (a • (ρ * θ)) = C (a • multiindex_coefficient S fun _ => p - 1) := by
  obtain ⟨N, q, n, r⟩ := h.siegel_lattice_integrality m z
  obtain ⟨θ, t, r⟩ := r 1 0 fun l => by rw [one_mul, zero_add]; exact h.trdeg_of_independent_coordinate_polynomials (h.bas.2.2 l)
  obtain ⟨Q, d, rfl⟩ := exists_polynomial_repr_of_mem_power q
  obtain ⟨α, s⟩ := support_nonempty.2 (fun e : Q = 0 => n (by rw [e, map_zero]))
  have b : ∀ α ∈ Q.support, ∀ i, α i < p := fun α s i => ((monomial_le_degreeOf i s).trans ((degreeOf_le_totalDegree Q i).trans d)).trans_lt l
  refine ⟨(Q.coeff α)⁻¹ • (multiindex_coefficient S (fun i => p - 1 - α i) * θ), smul_mem _ _ (h.mul (pow_le_pow_left' h.parameter_le_volume _ (multiindex_coefficient_mem_pow _)) t (Nat.add_le_add_right
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => Nat.sub_le _ _).trans_eq (by simp)) _)), fun a => ?_⟩
  rw [mul_smul_comm, mul_left_comm, ← r, mul_one, aeval_def, eval₂_eq', Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, map_sum,
    Finset.sum_eq_single_of_mem α s fun β s' n => ?_] <;> rw [← Algebra.smul_def, mul_smul_comm]
  · rw [inv_smul_smul₀ (mem_support_iff.1 s)]
    exact congrArg (C <| a • ·) ((multiindex_coefficient_add _ α).symm.trans (congrArg _ (funext fun i => Nat.sub_add_cancel (Nat.le_sub_one_of_lt (b α s i)))))
  · obtain ⟨i, n⟩ := DFunLike.ne_iff.1 n
    rw [smul_smul, smul_smul]
    refine (congrArg (C <| _ • ·) (multiindex_coefficient_add _ β).symm).trans ((c.exists_monic_division_degree_bound _ _).trans (mul_eq_zero_of_right _ ((c.mon _ _ fun i =>
      Nat.mod_lt _ c.pos).2 ⟨i, ?_⟩)))
    have := b α s i
    have := b β s' i
    show (p - 1 - α i + β i) % p + 1 ≠ p
    obtain u | u := lt_or_ge (p - 1 - α i + β i) p
    · rw [Nat.mod_eq_of_lt u]; omega
    · rw [Nat.mod_eq_sub_mod u, Nat.mod_eq_of_lt (by omega)]; omega
variable (f : S.Full_1 a n e)
include f
theorem lie_comparison_of_sequence_inclusion (l : ν.D * (e + (a + ν.c + 1) + 2 * ν.d) + e + (a + ν.c + 1) < p) (m : g ∈ S.V ^ (a * p - (ν.κ + 1))) : C g ∈ S.E n a := by
  obtain ⟨Δ, d1, d2, d3⟩ := f.del
  obtain ⟨N, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := h.siegel_lattice_integrality (one_le.1 (pow_zero _).ge) one_ne_zero
  generalize ν.D * (0 + 2 * ν.d) = e₀ at n1 polynomial_bound_by_sixth_power
  have q := Nat.lt_pow_self (n := e₀ * (p * p)) h.two
  obtain ⟨r, hr⟩ : ∃ r, r = e₀ * (p * p) := ⟨_, rfl⟩
  rw [show ν.δ ^ _ = ν.δ ^ r by rw [hr]] at q
  clear hr
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := h.exists_nonvanishing_automorphy_multiplier (n := r) (j := a + ν.c + 1) (pow_ne_zero (p * p) power_growth_estimate_of_le_pow) (by omega)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le f.le
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' c.pos
  have shifted_commutator_sandwich_eq_zero : e₀ * ((p + 1) * (p + 1)) + ν.c * ν.δ ^ r + (ν.κ + 1) ≤ (ν.κ + 1 + a + ν.c + 1) * ν.δ ^ r := by
    linarith [Nat.le_mul_of_pos_right (ν.κ + 1) (Nat.zero_lt_of_lt q), Nat.zero_le (a * ν.δ ^ r)]
  have w := h.automorphy_factor_mem_product f (by omega) shifted_commutator_sandwich_eq_zero (h.mul ((pow_mul S.V _ _).ge
    (pow_mem_pow _ (pow_le_pow_left' h.parameter_le_volume _ n1) ((p + 1) * (p + 1)))) u1 le_rfl)
  obtain ⟨θ, t1, t2⟩ := c.addition_formula_derivatives h (i := e + (ν.κ + 1 + a + ν.c + 1)) (Submodule.mul_induction_on (C := (Δ * · ∈ _)) w
    (fun x b y d => by rw [mul_left_comm]; exact h.mul b (d3 y d) (by omega)) fun x y b d => by
      simpa only [mul_add] using add_mem b d) (mul_ne_zero d2 mem_subfield_of_algebraic_sequence) (by omega)
  obtain ⟨t, matrix_submodule_bound_combined⟩ := c.one
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show ν.κ + 1 + a + ν.c + 1 ≤ (ν.κ + 1 + a) * (p + 1) * (p + 1) from
    ((Nat.le_add_left _ _).trans l.le).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [show (ν.κ + 1 + a) * (p + 1) - (ν.κ + 1) = (ν.κ + 1 + a) * p + a from Nat.sub_eq_of_eq_add (by ring)] at m
  have v := h.mul (h.lie_word_mem_pow (n := r) (smul_mem _ t (h.mul (h.mul ((pow_mul S.V _ _).ge (pow_mem_pow _ m (p + 1))) d1 le_rfl) t1
    (n := j) (by rw [Nat.add_sub_cancel]; linarith [Nat.zero_le ν.κ])))) u1 le_rfl
  have e1 := h.automorphy_factor_lie_word_mul r (ν.κ + 1 + a + ν.c + 1) j (t • (g ^ (p + 1) * Δ * θ)) (N ^ ((p + 1) * (p + 1)) * u)
  rw [← hj, mul_left_comm, pow_mul] at e1
  generalize S.Mie_100 r j _ * u = θ' at v e1
  have e2 := congrArg (fun x => C (C x)) e1
  simp only [c.automorphy_factor_submodule, c.lin] at e2
  rw [← mul_one g, ← matrix_submodule_bound_combined, ← t2, ← c.lin, mul_smul_comm, mul_right_comm Δ, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc,
    pow_mul N, ← e2]
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show e₀ + (ν.κ + 1) ≤ (ν.κ + 1 + a) * ν.δ ^ r by
    linarith [Nat.zero_le (ν.κ * e₀), Nat.mul_le_mul (Nat.le_add_right (ν.κ + 1) a) (show e₀ + 1 ≤ ν.δ ^ r from
      (Nat.le_mul_of_pos_right e₀ (by positivity)).trans_lt q)])
  obtain ⟨η, mixed_anticommutator_eq_scaled_delta, y2⟩ := polynomial_bound_by_sixth_power (C (C θ')) s fun l => by
    rw [mul_comm, ← c.lin, ← c.lin, c.tr, c.tr, ← pow_mul]
    refine c.P (j := (p + 1) * (s + ν.d) + p * (ν.κ + 1)) (c.P (h.trdeg_of_independent_coordinate_polynomials (h.mul ((pow_mul S.V _ _).ge (pow_mem_pow _ (h.bas.2.2 l) _)) v
      le_rfl)) ?_) (le_of_eq (by ring))
    linarith [congr($hj * ν.δ ^ r), congr($hs * ((p + 1) * (p + 1)))]
  simpa only [y2, one_mul, Nat.sub_self, pow_zero] using h.automorphy_factor_mem_product f le_rfl (r := r) (by omega) mixed_anticommutator_eq_scaled_delta
theorem exists_theta_mem_mul_with_smul_identity {r b : ℕ} (l : ν.D * (i * ν.δ ^ r + 2 * ν.d) + i * ν.δ ^ r < p) (m : ρ ∈ S.V ^ i) (z : ρ ≠ 0) (u : a ≤ j) (u' : a ≤ b)
    (q : j + i = b * p) (w : g ∈ S.E r b) : ∃ θ ∈ S.V ^ (j - a) * S.E n a, ∀ t : Ω, C (t • (ρ * θ)) = C (t • multiindex_coefficient S fun _ => p - 1) * g := by
  have o : ∀ {i j b ρ g}, ν.D * (i + 2 * ν.d) + i < p → ρ ∈ S.V ^ i → ρ ≠ 0 → a ≤ j → a ≤ b → j + i = b * p → g ∈ S.V ^ (b - (ν.κ + 1)) →
      ∃ θ ∈ S.V ^ (j - a) * S.E n a, ∀ t : Ω, C (t • (ρ * θ)) = C (t • multiindex_coefficient S fun _ => p - 1) * g := fun {i j b ρ g} l m z u u' q w => by
    obtain ⟨θ, t1, t2⟩ := c.addition_formula_derivatives h m z (by omega)
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (f.le.trans u')
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' c.pos
    exact ⟨_, h.pow_le_product_of_full f u (by rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]; nlinarith) (h.mul ((pow_mul S.V _ _).ge
      (pow_mem_pow _ w (p + 1))) t1 le_rfl), fun t => by rw [mul_left_comm, ← mul_smul_comm, c.lin, t2, mul_comm]⟩
  induction r generalizing i j b ρ g with
  | zero => exact o (by simpa using l) m z u u' q w
  | succ r ih =>
    obtain ⟨g₁, w₁, _, ⟨g₂, w₂, rfl⟩, rfl⟩ := mem_sup.1 w
    have := Nat.le_mul_of_pos_right i (pow_pos (two_pos.trans_le h.two) (r + 1))
    obtain ⟨θ₁, s₁, t₁⟩ := o (by nlinarith) m z u u' q w₁
    obtain ⟨θ₂, s₂, t₂⟩ := ih (j := j * ν.δ) (by rwa [mul_assoc, ← pow_succ']) (h.list_product_mem m) (mul_ne_zero (pow_ne_zero _ h.cont_diff_and_polynomial_of_linear_generators.1)
      ((_root_.map_ne_zero _).2 z)) (by nlinarith [h.two]) (by nlinarith [h.two]) (by rw [← add_mul, q, mul_right_comm]) w₂
    refine ⟨_, add_mem s₁ (h.transform_mem_product_of_full f u s₂), fun t => ?_⟩
    obtain ⟨x, y⟩ := mem_one.1 (c.mon t (fun _ => p - 1) fun _ => Nat.sub_lt c.pos one_pos).1
    rw [mul_add, smul_add, map_add, t₁, mul_add, ← h.transfer_shift_mul j i, q, ← map_smul]
    exact congrArg _ ((c.automorphy_factor_submodule 1 b _).trans (by rw [t₂, ← y, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]; rfl))
end CartierOperator
theorem exists_intermediate_field_with_indep_generators (valuation_extension_condition_holds_3 : cartier_operator_data_existence) (homogeneous_relations_change_basis : bounded_splitting_with_affine_relations) (exists_maximal_ideal_of_valuation : iterate_continuity_condition) : theta_valuation_condition := fun ν a n e => ((eventually_gt_atTop _).and (eventually_gt_atTop
    (ν.D * (e * ν.δ ^ n + 2 * ν.d) + e * ν.δ ^ n))).mono fun p l hp k _ _ _ Ω Y R _ _ _ _ _ _ _ _ _ S h f C c => by
  replace c := cartier_operator_of_perfect_field valuation_extension_condition_holds_3 homogeneous_relations_change_basis exists_maximal_ideal_of_valuation hp h c
  refine ⟨fun g => c.lie_comparison_of_sequence_inclusion h f l.1, fun g w => ?_⟩
  obtain ⟨Δ, d1, d2, d3⟩ := f.del
  have := f.le
  obtain ⟨j, q⟩ := Nat.exists_eq_add_of_le (show a + e ≤ a * p by nlinarith [l.1, Nat.zero_le (ν.D * (e + (a + ν.c + 1) + 2 * ν.d))])
  obtain ⟨θ, s, t⟩ := c.exists_theta_mem_mul_with_smul_identity h f l.2 d1 d2 (a.le_add_right j) le_rfl (by omega) w
  exact ⟨_, Submodule.mul_induction_on (C := (Δ * · ∈ _)) s (fun x b y d => by
    rw [mul_left_comm]; exact h.mul b (d3 y d) (by omega)) fun x y b d => by simpa only [mul_add] using add_mem b d, t⟩
end
end ValuedFieldExtensions_3.DifferentialGeneratingSystem
