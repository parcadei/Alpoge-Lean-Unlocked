module

public import P.PowMulModByMonic_M83759
public import P.MeasureMapDifferenceBound_M60017
public import P.ResidueCongrMul_M85138

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors.RationalPlaceMatrix

open Ari_102 Ari_102.weighted_atlas_transform Matrix Polynomial
open Ari_102.DenseRationalPlaceSystem hiding X

section Poly

def trdeg_of_independent_coordinate_polynomials (i : ℕ) (f : ℚ[X]) : ℚ[X] := ∑ r : Fin i, C (f.coeff r) * X ^ (r : ℕ)

theorem coeff_eq_eval_derivative (i : ℕ) (f : ℚ[X]) (d : ℕ) : (trdeg_of_independent_coordinate_polynomials i f).coeff d = if d < i then f.coeff d else 0 := by
  simp only [trdeg_of_independent_coordinate_polynomials, finset_sum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ r.isLt)

theorem degree_truncation_lt (i : ℕ) (f : ℚ[X]) : (trdeg_of_independent_coordinate_polynomials i f).degree < i := degree_sum_fin_lt _

theorem nat_degree_truncation_le_1 (i : ℕ) (f : ℚ[X]) : (trdeg_of_independent_coordinate_polynomials i f).natDegree ≤ i - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := r.isLt; omega)

theorem pow_dvd_sub_truncation (i : ℕ) (f : ℚ[X]) : X ^ i ∣ f - trdeg_of_independent_coordinate_polynomials i f := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_eq_eval_derivative, if_pos hd, sub_self]

theorem sub_pow_dvd_comp_sub {i : ℕ} {g : ℚ[X]} (a : ℚ) (h : X ^ i ∣ g) :
    (X - C a) ^ i ∣ g.comp (X - C a) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.comp (X - C a), by rw [mul_comp, X_pow_comp]⟩

theorem local_interpolant_congruence {i : ℕ} (a : ℚ) (P q : ℚ[X])
    (hq : ∀ j < i, (q * P.comp (X + C a) ^ i).coeff j = if j = 0 then 1 else 0) (c : ℕ) :
    (X - C a) ^ i ∣ (trdeg_of_independent_coordinate_polynomials i (q * trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c))).comp (X - C a) * P ^ i - X ^ c := by
  have h1 : X ^ i ∣ q * P.comp (X + C a) ^ i - 1 := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, hq d hd, coeff_one]
    simp
  have h2 := pow_dvd_sub_truncation i (q * trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c))
  have h3 := pow_dvd_sub_truncation i ((X + C a) ^ c)
  have h4 : X ^ i ∣ trdeg_of_independent_coordinate_polynomials i (q * trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c := by
    have e : trdeg_of_independent_coordinate_polynomials i (q * trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c =
        trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c) * (q * P.comp (X + C a) ^ i - 1) - ((X + C a) ^ c - trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c))
          - (q * trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c) - trdeg_of_independent_coordinate_polynomials i (q * trdeg_of_independent_coordinate_polynomials i ((X + C a) ^ c))) * P.comp (X + C a) ^ i := by
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 _) h3) (dvd_mul_of_dvd_left h2 _)
  have h5 := sub_pow_dvd_comp_sub a h4
  have e2 : (X + C a).comp (X - C a) = X := by simp
  simpa only [sub_comp, mul_comp, pow_comp, comp_assoc, e2, comp_X] using h5

theorem hermite_interpolation_identity {k : ℕ} (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ} (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    (∏ w, (X - C (a w))) ^ (s + i) ∣ ∑ v, (X - C (a v)) ^ s *
        (trdeg_of_independent_coordinate_polynomials i (q v * trdeg_of_independent_coordinate_polynomials i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) - (∏ w, (X - C (a w))) ^ s * X ^ c := by
  have hL : (∏ w, (X - C (a w))) ^ (s + i) = ∏ w, (X - C (a w)) ^ (s + i) :=
    (Finset.prod_pow _ _ _).symm
  rw [hL]
  refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ((pairwise_coprime_X_sub_C ha) hxy).pow)
    fun v _ => ?_
  obtain ⟨t, ht⟩ := local_interpolant_congruence (a v) (∏ w ∈ Finset.univ.erase v, (X - C (a w))) (q v) (hq v) c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_sub_right_comm]
  refine dvd_add ⟨(∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s * t, ?_⟩
    (Finset.dvd_sum fun w hw => ?_)
  · rw [← Finset.mul_prod_erase Finset.univ (fun w => X - C (a w)) (Finset.mem_univ v)]
    rw [mul_pow, pow_add, pow_add]
    linear_combination ((X - C (a v)) ^ s * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s) * ht
  · apply Dvd.dvd.mul_left
    apply pow_dvd_pow_of_dvd
    exact Finset.dvd_prod_of_mem (fun w' => X - C (a w'))
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hw).symm, Finset.mem_univ v⟩)

theorem exists_local_inverse_polynomials {k : ℕ} (hk : 0 < k) (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ}
    (hsi : 0 < s + i) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    ∑ v, (X - C (a v)) ^ s * (trdeg_of_independent_coordinate_polynomials i (q v * trdeg_of_independent_coordinate_polynomials i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) =
      ((∏ w, (X - C (a w))) ^ s * X ^ c) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
  have hm : (∏ w, (X - C (a w))).Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)
  have h_monic_17 : ((∏ w, (X - C (a w))) ^ (s + i)).Monic := hm.pow _
  rw [← modByMonic_eq_of_dvd_sub h_monic_17 (hermite_interpolation_identity a ha q hq c), (modByMonic_eq_self_iff h_monic_17).2]
  apply degree_lt_degree
  rw [hm.natDegree_pow, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  have hb : ∀ v ∈ (Finset.univ : Finset (Fin k)), natDegree ((X - C (a v)) ^ s *
      (trdeg_of_independent_coordinate_polynomials i (q v * trdeg_of_independent_coordinate_polynomials i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
      (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)) ≤ s + i - 1 + (s + i) * (k - 1) := by
    intro v _
    have e1 : ((X - C (a v)) ^ s).natDegree = s := by
      rw [(monic_X_sub_C (a v)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have e2 : ((trdeg_of_independent_coordinate_polynomials i (q v * trdeg_of_independent_coordinate_polynomials i ((X + C (a v)) ^ c))).comp (X - C (a v))).natDegree ≤ i - 1 := by
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact nat_degree_truncation_le_1 _ _
    have spe_100 : ((∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).natDegree = (s + i) * (k - 1) := by
      rw [(monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)).natDegree_pow,
        natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
      simp [natDegree_X_sub_C, Finset.card_erase_of_mem]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp [trdeg_of_independent_coordinate_polynomials]
    · calc _ ≤ _ := natDegree_mul_le
        _ ≤ _ := add_le_add natDegree_mul_le le_rfl
        _ ≤ _ := by
          rw [e1, spe_100]
          generalize (s + i) * (k - 1) = M at *
          omega
  refine (natDegree_sum_le_of_forall_le _ _ hb).trans_lt ?_
  show s + i - 1 + (s + i) * (k - 1) < (s + i) * k
  have h1 : (s + i) * k = (s + i) * (k - 1) + (s + i) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  rw [h1]
  generalize (s + i) * (k - 1) = M
  omega

theorem transcendence_basis_derivation_bound {p : ℚ[X]} {R : ℕ} (hp : p.degree < R) (r : ℚ[X]) :
    p.comp r = ∑ j : Fin R, C (p.coeff j) * r ^ (j : ℕ) := by
  conv_lhs => rw [← PolynomialMatrices_1.sum_coeff_mul_pow_eq_of_degree_lt_1 hp]
  simp only [sum_comp, mul_comp, C_comp, X_pow_comp]

theorem degree_monomial_mul_truncation (s i : ℕ) (f : ℚ[X]) : (X ^ s * trdeg_of_independent_coordinate_polynomials i f).degree < ((s + i : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_X_pow_mul', coeff_eq_eval_derivative]
  split_ifs <;> first | rfl | omega

end Poly

theorem matrix_mul_apply_eq_mul_vec {α β γ : Type} [Fintype β] (M : Matrix α β ℚ) (N : Matrix β γ ℚ)
    (x : α) (y : γ) : (M * N) x y = (M *ᵥ fun l => N l y) x := rfl

theorem symmetric_power_unipotent_apply (a : ℚ) (i e : ℕ) (l : Fin i) (c : Fin e) :
    (trunc ℚ i e * symmetric_power_matrix !![1, a; 0, 1] e) l c = ((X + C a) ^ (c : ℕ)).coeff l := by
  rw [Matrix.mul_apply]
  have hf : ∀ m : Fin e, symmetric_power_matrix !![1, a; 0, 1] e m c = ((X + C a) ^ (c : ℕ)).coeff m := by
    intro m
    simp [symmetric_power_matrix, matrix_row_polynomial]
  simp only [hf, trunc]
  by_cases hle : (l : ℕ) < e
  · rw [Finset.sum_eq_single ⟨l, hle⟩ (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), zero_mul])
      (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun h : (l : ℕ) = b => hle (by rw [h]; exact b.isLt)), zero_mul])]
    rw [coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt (natDegree_pow_le_of_le _ (natDegree_X_add_C a).le) (by have := c.isLt; omega)

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def polynomial_pair_matrix_2 (q : Fin k → ℚ[X]) (i e : ℕ) : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin e) ℚ :=
  Matrix.of fun transform_germ_unique n => (rectangular_polynomial_matrix ((Polynomial.X : ℚ[X]) ^ (2 * F.local_pair_relation - i)) i (2 * F.local_pair_relation) *
    rectangular_polynomial_matrix (q transform_germ_unique.2) i i * induced_rectangular_matrix (F.E.g transform_germ_unique.2) i e) transform_germ_unique.1 n

theorem local_interpolant_coeff (q : Fin k → ℚ[X]) (i e : ℕ) (j : Fin (2 * F.local_pair_relation)) (v : Fin k) (c : Fin e) :
    polynomial_pair_matrix_2 F q i e (j, v) c =
      (X ^ (2 * F.local_pair_relation - i) * trdeg_of_independent_coordinate_polynomials i (q v * trdeg_of_independent_coordinate_polynomials i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))).coeff j := by
  have hg : F.E.g v = !![1, -(F.node v : ℚ); 0, 1] := by
    rw [F.E.cast v, F.node_value_eq v]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200, cast_int_matrix]
  have blo_104 : (fun l => induced_rectangular_matrix (F.E.g v) i e l c) =
      PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients i (trdeg_of_independent_coordinate_polynomials i ((X + C (F.node v : ℚ)) ^ (c : ℕ))) := by
    funext l
    rw [hg, com_125.induced_shear_eq_trunc_mul_symm_power, symmetric_power_unipotent_apply]
    simp only [PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients, coeff_eq_eval_derivative, if_pos l.isLt]
  have hcol : (fun l => (rectangular_polynomial_matrix (q v) i i * induced_rectangular_matrix (F.E.g v) i e) l c) =
      PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients i (trdeg_of_independent_coordinate_polynomials i (q v * trdeg_of_independent_coordinate_polynomials i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))) := by
    funext l
    rw [matrix_mul_apply_eq_mul_vec, blo_104, PolynomialMatrices_1.dimension_mul_polynomial _ (degree_truncation_lt _ _)]
    simp only [PolynomialMatrices_1.eval_two_relation_of_algebraic_coefficients, coeff_eq_eval_derivative, if_pos l.isLt]
  unfold polynomial_pair_matrix_2
  rw [Matrix.of_apply, Matrix.mul_assoc, matrix_mul_apply_eq_mul_vec, hcol,
    PolynomialMatrices_1.dimension_mul_polynomial _ (degree_truncation_lt _ _)]
  rfl

theorem node_interpolation_of_inverse {i : ℕ} (hi : i ≤ 2 * F.local_pair_relation) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * ((F.indexed_int_polynomial v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0) (e : ℕ) :
    cast_int_matrix ℚ (lift F (2 * F.local_pair_relation - i) e) = cast_int_matrix ℚ F.lie_coordinate_transform * polynomial_pair_matrix_2 F q i e := by
  obtain ⟨a, h_arg_1638⟩ : ∃ a : Fin k → ℚ, a = fun v => (F.node v : ℚ) := ⟨_, rfl⟩
  have hav : ∀ v, (F.node v : ℚ) = a v := fun v => by rw [h_arg_1638]
  have ha : Function.Injective a := by
    intro x y h
    rw [← hav, ← hav] at h
    exact F.inj (by exact_mod_cast h)
  have h_loc_10207 : ∀ v, (F.indexed_int_polynomial v).map (Int.castRingHom ℚ) = ∏ w ∈ Finset.univ.erase v, (X - C (a w)) := by
    intro v
    simp only [IntegralNodeData.indexed_int_polynomial, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  have hPi : F.prime_polynomial.map (Int.castRingHom ℚ) = ∏ w, (X - C (a w)) := by
    simp only [IntegralNodeData.prime_polynomial, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  obtain ⟨s, hs⟩ : ∃ s, 2 * F.local_pair_relation = s + i := ⟨2 * F.local_pair_relation - i, by omega⟩
  have hsub : 2 * F.local_pair_relation - i = s := by omega
  have hk : 0 < k := by have := F.two_le; omega
  have hsi : 0 < s + i := by have := F.one_le_pair_relation; omega
  have hq' : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0 := by
    intro v j hj
    rw [← h_loc_10207, ← hav]
    exact hq v j hj
  have h_monic_17 : (F.prime_polynomial ^ (2 * F.local_pair_relation)).Monic :=
    (monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _).pow _
  have h_loc_542 : ∀ (n : Fin (k * (2 * F.local_pair_relation))) (j : Fin (2 * F.local_pair_relation)) (v : Fin k), cast_int_matrix ℚ F.lie_coordinate_transform n (j, v) =
      ((X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).coeff n := by
    intro n j v
    have hm : ((X - C (F.node v)) ^ (j : ℕ) * F.indexed_int_polynomial v ^ (2 * F.local_pair_relation)).map (Int.castRingHom ℚ) =
        (X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, h_loc_10207, Polynomial.map_sub, map_X,
        map_C, ← hs, eq_intCast, hav]
    rw [← hm, coeff_map]
    rfl
  ext n c
  have hL : cast_int_matrix ℚ (lift F (2 * F.local_pair_relation - i) e) n c =
      (((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i)).coeff n := by
    have hm : ((F.prime_polynomial ^ s * X ^ (c : ℕ)) %ₘ F.prime_polynomial ^ (2 * F.local_pair_relation)).map (Int.castRingHom ℚ) =
        ((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
      rw [map_modByMonic _ h_monic_17, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hPi, hs]
    rw [← hm, coeff_map, ← hsub]
    rfl
  rw [hL, ← exists_local_inverse_polynomials hk a ha hsi q hq' (c : ℕ), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
    finset_sum_coeff]
  refine Finset.sum_congr rfl fun v _ => ?_
  have exists_weighted_homogeneous_monic_relation := degree_monomial_mul_truncation s i (q v * trdeg_of_independent_coordinate_polynomials i ((X + C (a v)) ^ (c : ℕ)))
  rw [← hs] at exists_weighted_homogeneous_monic_relation
  have hc := transcendence_basis_derivation_bound exists_weighted_homogeneous_monic_relation (X - C (a v))
  rw [mul_comp, X_pow_comp] at hc
  rw [hc, Finset.sum_mul, finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h_loc_542, local_interpolant_coeff, hav, hsub, mul_assoc, coeff_C_mul, mul_comm]

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrixMinors.RationalPlaceMatrix
