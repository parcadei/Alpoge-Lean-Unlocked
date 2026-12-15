import P.ExistsRankBoundOfValuationLe_M71128
import P.PlaceBoundConstMul_M30367

noncomputable section
namespace w_arith.EffectiveForm_1.GeneratorIndependence
open IntermediateFieldIndependence_2 IntermediateField FiniteSupportSpan
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)

omit [IsCurveFunctionField k K] in
theorem derivation_functional_linear (a b : ℤ) (D1 D2 : CartierDivisor k K) :
    CartierDivisor.finrank_adjoin_le_card_of_galois_labels (a • D1 + b • D2) = a * D1.finrank_adjoin_le_card_of_galois_labels + b * D2.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

omit [IsCurveFunctionField k K] in
theorem degree_nonneg_of_effective (D : CartierDivisor k K) (h : 0 ≤ D) : 0 ≤ D.finrank_adjoin_le_card_of_galois_labels :=
  Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp h P

include L

theorem local_bound_pow {P : Place_1 k K} {a : ℤ} {f : K} (h : P.finrank_le_sum_local_contributions a f) (m : ℕ) :
    P.finrank_le_sum_local_contributions (m * a) (f ^ m) := by
  induction m with
  | zero => simpa using constant_regular_at_place L P 1
  | succ m ih =>
    rw [pow_succ]
    have := place_bound_const_mul L ih h
    push_cast
    convert this using 2; ring

theorem minpoly_criterion_le {x y : K} (hP : intermediate_field_polynomial_condition_8) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : frobenius_filtration_independence_bound k y ≤ n) : prime_matrix_condition_of_siegel_geometry k K ≤ n ^ 2 := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  obtain ⟨determinant_product_equations, h_le_6491, h_arg_13692, hxE⟩ := (hPl.le x (frobenius_filtration_independence_bound k x)).mp le_rfl
  obtain ⟨Con_100, h_arg_12055, h_arg_1802, h_loc_18099⟩ := (hPl.le y (frobenius_filtration_independence_bound k y)).mp le_rfl
  have h_le_1719 : frobenius_filtration_independence_bound k x ≤ determinant_product_equations.finrank_adjoin_le_card_of_galois_labels.toNat :=
    (hPl.le x _).mpr ⟨determinant_product_equations, h_le_6491, Int.self_le_toNat _, hxE⟩
  set N := Module.finrank k⟮x⟯ K with h_loc_22791
  set g := prime_matrix_condition_of_siegel_geometry k K with hg
  have h_le_6698 : 0 ≤ Con_100.finrank_adjoin_le_card_of_galois_labels := degree_nonneg_of_effective Con_100 h_arg_12055
  let E : CartierDivisor k K := ((2 * g : ℕ) : ℤ) • determinant_product_equations + ((N : ℤ) - 1) • Con_100
  have h_loc_13957 : E.finrank_adjoin_le_card_of_galois_labels = ((2 * g : ℕ) : ℤ) * determinant_product_equations.finrank_adjoin_le_card_of_galois_labels + ((N : ℤ) - 1) * Con_100.finrank_adjoin_le_card_of_galois_labels := derivation_functional_linear _ _ _ _
  have h_loc_5202 : ∀ P, E P = ((2 * g : ℕ) : ℤ) * determinant_product_equations P + ((N : ℤ) - 1) * Con_100 P := by
    intro P; simp [E]
  have hmem : ∀ p : Fin (2 * g + 1) × Fin N, x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ galois_double_theta_translate k E := by
    intro p
    rw [L.algebraic_extension_condition_1 k K]
    intro P
    have hx := (L.algebraic_extension_condition_1 k K determinant_product_equations x).mp hxE P
    have hy' := (L.algebraic_extension_condition_1 k K Con_100 y).mp h_loc_18099 P
    have h1 := place_bound_const_mul L (local_bound_pow L hx p.1) (local_bound_pow L hy' p.2)
    apply place_order_antitone L h1
    have a1 : 0 ≤ determinant_product_equations P := by simpa using Finsupp.le_def.mp h_le_6491 P
    have a2 : 0 ≤ Con_100 P := by simpa using Finsupp.le_def.mp h_arg_12055 P
    have evr_100 : ((p.1 : ℕ) : ℤ) ≤ ((2 * g : ℕ) : ℤ) := by have := p.1.2; omega
    have blm_100 : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    rw [h_loc_5202]
    nlinarith
  have hli := (linear_independent_pow_mul_pow L hxc htop).comp (fun p : Fin (2 * g + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  haveI := L.field_algebra_condition_18 k K E
  have h_linIndep_29 : LinearIndependent k (fun p : Fin (2 * g + 1) × Fin N =>
      (⟨x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ), hmem p⟩ : galois_double_theta_translate k E)) :=
    LinearIndependent.of_comp (galois_double_theta_translate k E).subtype hli
  have hcard := h_linIndep_29.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have c0 : (N : ℤ) ≤ determinant_product_equations.finrank_adjoin_le_card_of_galois_labels := by omega
  have integer_ring_criterion_of_saturation : (1 : ℤ) ≤ N := by omega
  have h_loc_15676 : 2 * (g : ℤ) - 2 < E.finrank_adjoin_le_card_of_galois_labels := by
    rw [h_loc_13957]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) g) (by linarith : (0 : ℤ) ≤ determinant_product_equations.finrank_adjoin_le_card_of_galois_labels - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (N : ℤ) - 1) h_le_6698]
  have h_loc_4634 := L.field_algebra_condition_16 k K E h_loc_15676
  rw [h_loc_13957] at h_loc_4634
  have c1 : (determinant_product_equations.finrank_adjoin_le_card_of_galois_labels : ℤ) ≤ N := by omega
  have c2 : (N : ℤ) ≤ n := by exact_mod_cast hN
  have curve_point_vanishing_of_fiber_hypotheses : (Con_100.finrank_adjoin_le_card_of_galois_labels : ℤ) ≤ n := by omega
  have curve_point_bound_of_auxiliary_bounds : ((2 * g + 1) * N : ℕ) ≤ Module.finrank k (galois_double_theta_translate k E) := hcard
  zify at curve_point_bound_of_auxiliary_bounds
  push_cast at h_loc_4634 curve_point_bound_of_auxiliary_bounds ⊢
  nlinarith

end w_arith.EffectiveForm_1.GeneratorIndependence
