module
public import P.EffectiveFormBoundMono_M24314
public import P.ExistsCommonDenominatorMvPolynomial_M02096
public import P.WittConstraintSpecializationBound_M49081
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.number_field_absolute_value_condition_33
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype Matrix
open scoped Nat

namespace PolynomialSubstitution_2

def polynomial_relation_matrix {R κ σ μ ν : Type} [CommRing R] [DecidableEq μ] (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    Matrix μ ((κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν)) (MvPolynomial σ R) :=
  Matrix.of fun j x => match x with
    | .inl (t, k) => D t j * F k
    | .inr (.inl (j', l, k)) => if j' = j then F l * F k else 0
    | .inr (.inr (j', i)) => if j' = j then H i else 0

variable {R S κ σ μ ν : Type} [CommRing R] [CommRing S] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq μ]

theorem relation_matrix_mul_vec_apply (F : μ → MvPolynomial σ R) (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R)
    (x : (κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν) → MvPolynomial σ R) (j : μ) :
    (polynomial_relation_matrix F H D *ᵥ x) j = ∑ t, D t j * ∑ k, x (.inl (t, k)) * F k +
      ∑ l, ∑ k, x (.inr (.inl (j, l, k))) * (F l * F k) + ∑ i, x (.inr (.inr (j, i))) * H i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, polynomial_relation_matrix,
    Matrix.of_apply]
  rw [add_assoc]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem map_polynomial_relation_matrix_1 (f : MvPolynomial σ R →+* MvPolynomial σ S) (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    (polynomial_relation_matrix F H D).map f = polynomial_relation_matrix (fun j => f (F j)) (fun i => f (H i)) fun t j => f (D t j) := by
  ext j x
  rcases x with ⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩ <;> simp [polynomial_relation_matrix, apply_ite f]

end PolynomialSubstitution_2

open PolynomialSubstitution_2 in
theorem integral_extension_statement_holds : lift_integrality_of_rank_one_root_relations := by
  intro G G' hGG' coefficient_linear_map_3 hrel E g ι κ _ _ w z hw hz hs N hN hdvd
  classical
  have h_loc_21843 : Num_100 G := hGG'.1
  have h_loc_10605 : polynomial_elimination_principle G := coefficient_linear_map_3.2.2.1
  obtain ⟨h, hh, h_arg_1810⟩ := hrel E g ι w hw
  have wed_100 : E.Inv_100 (2 * g) (Sum.elim z w) := by
    refine ⟨by have := hw.1; omega, by rw [Fintype.card_sum]; have := hw.2.1; have := hz.2.1; omega, ?_⟩
    rintro (t | i)
    · obtain ⟨P, hP0, hPb, hPz⟩ := hz.2.2 t
      exact ⟨P, hP0, effective_form_bound_mono (by omega) hPb, hPz⟩
    · obtain ⟨P, hP0, hPb, hPz⟩ := hw.2.2 i
      exact ⟨P, hP0, effective_form_bound_mono (by omega) hPb, hPz⟩
  obtain ⟨F, hF, h_arg_11226⟩ := hrel E (2 * g) (κ ⊕ ι) (Sum.elim z w) wed_100
  obtain ⟨e, c, d, hq⟩ := witt_constraints_of_combined_coordinates w z F h (G (2 * g))! (G g)! (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _) (fun j => (hF j).1) h_arg_11226 h_arg_1810 hs
  have h2g : 2 * g ≤ G^[1] g := by
    have := h_loc_21843.lev_100 (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
    simpa [two_mul] using this
  have par_101 : G (2 * g) ≤ G^[2] g := h_loc_21843.apply_le_iterate_succ h2g
  have hgm : 2 * g < G (2 * g) := h_loc_21843.weight_lt_of_boundary_bound _
  have h_le_7725 : G g ≤ G (2 * g) := h_loc_21843.1 (by omega)
  have h_le_2863 : 3 ≤ G^[2] g := le_trans (by norm_num) (h_loc_21843.thousand_le_majorant g)
  have h_le_2751 : 5 ≤ G^[3] g := h_loc_21843.up (le_trans (by norm_num) (h_loc_21843.thousand_le_majorant g)) (by norm_num)
  have thr_100 : G (2 * g) ^ 3 ≤ G^[3] g := h_loc_21843.pow_le_span_bounded_monomials par_101 h_le_2863
  have hsize : 5 * G (2 * g) ^ 3 ≤ G^[4] g := h_loc_21843.mat_101 h_le_2751 thr_100
  have real_log_identity : G (5 * G (2 * g) ^ 3) ≤ G^[5] g := h_loc_21843.apply_le_iterate_succ hsize
  have h_lt_203 : 1 ≤ G (2 * g) := by omega
  have hmM : G (2 * g) ≤ G (2 * g) ^ 3 := Nat.le_self_pow (by norm_num) (G (2 * g))
  have hmm : G (2 * g) * G (2 * g) ≤ G (2 * g) ^ 3 := by rw [pow_three]; exact Nat.le_mul_of_pos_left _ h_lt_203
  have h_loc_21605 : G (2 * g) ≤ 5 * G (2 * g) ^ 3 := by omega
  have hκ : card κ ≤ g := hz.2.1
  have hι : card ι ≤ g := hw.2.1
  let H : Fin (G g) → MvPolynomial (κ ⊕ ι) ℤ := fun i => rename Sum.inr (h i)
  let A := polynomial_relation_matrix F H fun t j => pderiv (Sum.inl t) (F j)
  have h_loc_18716 : projective_point_field_condition (5 * G (2 * g) ^ 3) A := by
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : card κ * G (2 * g) ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_right _ (by omega)
      have h2 : G (2 * g) * G g ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_left _ h_le_7725
      have h3 : G (2 * g) * G (2 * g) * G (2 * g) = G (2 * g) ^ 3 := by ring
      linarith
    · rintro j (⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩)
      · have hA : A j (.inl (t, k)) = pderiv (Sum.inl t) (F j) * F k := rfl
        rw [hA]
        exact effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add (bounded_pderiv_3 (hF j).2 (Sum.inl t)) (hF k).2)
      · have hA : A j (.inr (.inl (j', l, k))) = if j' = j then F l * F k else 0 := rfl
        rw [hA]
        split_ifs
        · exact effective_form_bound_mono (g := G (2 * g) + G (2 * g)) (by omega) (mv_polynomial_mul_bounded_add (hF l).2 (hF k).2)
        · exact bounded_zero_1 _
      · have hA : A j (.inr (.inr (j', i))) = if j' = j then H i else 0 := rfl
        rw [hA]
        split_ifs
        · exact effective_form_bound_mono (g := G g) (by omega) (bounded_rename_of_le _ (hh i).2)
        · exact bounded_zero_1 _
  have hb : ∀ j, Bounded_1 (5 * G (2 * g) ^ 3) (F j) := fun j => effective_form_bound_mono h_loc_21605 (hF j).2
  have hex : ∃ x, A.map (map_int_coefficients ℚ) *ᵥ x = map_int_coefficients ℚ ∘ F := by
    refine ⟨fun x => match x with
      | .inl (t, k) => e t k
      | .inr (.inl (j, l, k)) => c j l k
      | .inr (.inr (j, i)) => d j i, ?_⟩
    funext j
    rw [map_polynomial_relation_matrix_1, relation_matrix_mul_vec_apply, Function.comp_apply, hq j]
    simp only [H, pderiv_map]
  obtain ⟨N₀, x, h_lt_913, h_le_4236, -, hx⟩ := h_loc_10605 (5 * G (2 * g) ^ 3) (κ ⊕ ι) (Fin (G (2 * g))) _ A F h_loc_18716 hb hex
  have hN₀ : N₀ ∣ N :=
    (Nat.dvd_factorial h_lt_913 ((h_le_4236.trans real_log_identity).trans (hGG'.le le_rfl (by norm_num)))).trans hdvd
  have hn₁ : (G (2 * g))! ∣ N :=
    (Nat.factorial_dvd_factorial (hGG'.le par_101 (by norm_num))).trans hdvd
  refine witt_constraint_specialization_bound w z F h N (G (2 * g))! N₀ hN hn₁ hN₀ (fun j => (hF j).1) h_arg_11226 (fun i => (hh i).1)
    (fun t k => x (.inl (t, k))) (fun j l k => x (.inr (.inl (j, l, k)))) (fun j i => x (.inr (.inr (j, i)))) ?_
  intro j
  have := congrFun hx j
  rw [relation_matrix_mul_vec_apply, Pi.smul_apply] at this
  exact this.symm

end w_arith.number_field_absolute_value_condition_33
