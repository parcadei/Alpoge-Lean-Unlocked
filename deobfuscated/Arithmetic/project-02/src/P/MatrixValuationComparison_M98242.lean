import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_comparison_1 : matrix_column_bound := by
  intro T hb hI _ h1 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM hS E hE A hA φ hφ ha g hg'
  have hC := T.exists_map_of_projective_relations.has_100
  have block_diagonal_adjoint := hb L Ω F t₀ hB X b S M hM.pre
  choose! a a1 a2 using ha
  choose! d d1 d2 using h1 L Ω F t₀ hB hg X b S M hM hS 30 (by norm_num) E hE
  choose ρ r1 u u1 v v1 r2 using fun β => (T.loc.split L Ω F t₀ hB X b S M hM.pre β).2 _ (((block_diagonal_adjoint 30).1 g).mp hg' β)
  have a3 : ∀ β ∈ E, a β ∈ exists_ball_differentiable_scaled_chart X b.1 2 := fun β h => (block_diagonal_adjoint 2).2.2.1 (valuation_witness_mono (fun _ h => mem_valuation_witness (hA h)) (a1 β h))
  have m1 : ∑ β ∈ E, ρ β • (a β * d β) ∈ exists_simultaneous_valuation_witness (hom_100 b.1) (prods_1 A (exists_ball_differentiable_scaled_chart X b.1 30)) := valuation_witness_sum_smul _ _ fun β h =>
    valuation_witness_smul (r1 β) (map_mem_valuation_witness (.mulRight Ω (d β)) (fun a h' => mem_valuation_witness (by exact ⟨a, h', _, d1 β h, rfl⟩)) (a1 β h))
  refine ⟨φ * g - ∑ β ∈ E, ρ β • (a β * d β), (block_diagonal_adjoint 32).2.2.1 ?_, fun β hβ => ?_, by simpa using m1⟩
  · rw [sub_eq_add_neg, ← neg_one_smul Ω (_ : F)]
    refine weierstrass_operator_add (mem_valuation_witness ((block_diagonal_adjoint 2).2.2.2 30 ⟨φ, hφ, g, hg', rfl⟩)) (valuation_witness_smul (by simp) (valuation_witness_mono ?_ m1))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mem_valuation_witness ((block_diagonal_adjoint 2).2.2.2 30 ⟨x, hA hx, y, hy, rfl⟩)
  obtain ⟨-, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -, tensor_valuation_bound, -⟩ := hI L Ω F t₀ hB X b S M hM.pre β
  have shifted_commutator_sandwich_eq_zero := Finset.sum_induction _ (comparison_condition_at M β) derivation_coordinate_eq_sum eventually_eq_of_equal_invariants fun γ (h : γ ∈ E) =>
    deriv_eq_sub_base_value _ (tensor_valuation_bound (-ρ γ) (by simpa using r1 γ) _ (((block_diagonal_adjoint 2).1 _).mp (a3 γ h) β)) _ (d2 γ h β hβ)
  convert derivation_coordinate_eq_sum _ _ (derivation_coordinate_eq_sum _ _ (deriv_eq_sub_base_value _ (((block_diagonal_adjoint 30).1 g).mp hg' β) _ (a2 β hβ))
    (deriv_eq_sub_base_value _ (((block_diagonal_adjoint 2).1 _).mp (a3 β hβ) β) _ ⟨_, u1 β, _, v1 β, rfl⟩)) shifted_commutator_sandwich_eq_zero using 1
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hβ, sub_mul,
    Finset.sum_mul, map_neg, neg_mul, Finset.sum_neg_distrib, Algebra.smul_def]
  rw [Finset.sum_congr rfl fun γ _ => show algebraMap Ω F (ρ γ) * (a γ * d γ) * M.gen X β ^ 32 =
    algebraMap Ω F (ρ γ) * (a γ * M.gen X β ^ 2) * (d γ * M.gen X β ^ 30) by ring]
  linear_combination a β * M.gen X β ^ 2 * r2 β

end w_arith.ValuedFieldExtensions_5.Loc
