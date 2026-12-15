module
public import P.BoundedDegreeValues_M35595
public import P.AbsIntCastLe_M30751
public import P.HeightMulLe_M99787
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M49430

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V.EffectiveForm_1 AbcStatement_1 UniqueFactorizationMonoid
open Corollaries_1.Curves_1.NumberFieldMvPolynomial

section Discriminant

private lemma discr_eq_signed_resultant {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have h2 : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hf.leadingCoeff]
  linear_combination (-f.discr) * h2

private lemma discr_ne_zero_of_integral_family {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P : F[X][X]} {t y : K} (hP : IntegralProjectiveFamily P t y) (hm : P.Monic) : P.discr ≠ 0 := by
  let L := IntermediateField.adjoin F {t}
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let φ : F[X] →+* L := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have h_monic_31 : (P.map φ).Monic := hm.map φ
  have h_loc_7783 : (P.map φ).natDegree = P.natDegree := hm.natDegree_map φ
  have hcomp : (algebraMap L K).comp φ = (Polynomial.aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ]
  have scaled_root_bound : Polynomial.aeval y (P.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hP.root
  have hint : IsIntegral L y := ⟨P.map φ, h_monic_31, scaled_root_bound⟩
  have htop : IntermediateField.adjoin L {y} = ⊤ :=
    IntermediateField.restrictScalars_eq_top_iff.mp
      (by rw [IntermediateField.adjoin_simple_adjoin_simple]; exact hP.adjoin_eq)
  have exists_weighted_homogeneous_monic_relation : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      hP.natDegree_eq]
  have h_loc_23490 : P.map φ = minpoly L y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_monic_31
      (minpoly.dvd L y scaled_root_bound) (by rw [h_loc_7783, exists_weighted_homogeneous_monic_relation])
  have hsep : (P.map φ).Separable :=
    h_loc_23490 ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hres : resultant (P.map φ) (derivative (P.map φ)) ≠ 0 := resultant_ne_zero _ _ hsep
  intro h0
  apply hres
  have h_ne_zero_432 : resultant P (derivative P) P.natDegree (P.natDegree - 1) = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hP.natDegree_pos), h0, mul_zero]
  rw [natDegree_derivative, h_loc_7783, derivative_map, resultant_map_map, h_ne_zero_432, map_zero]

private lemma nat_degree_det_le_card_mul {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F[X]) {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

private lemma degree_discr_le {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) : P.discr.natDegree ≤ 2 * g ^ 2 := by
  have h_loc_13041 : ∀ i, ((derivative P).coeff i).natDegree ≤ g := fun i => by
    rw [coeff_derivative]
    have h1 : ((i : F[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_add_one, natDegree_natCast]
    calc _ ≤ (P.coeff (i + 1)).natDegree + ((i : F[X]) + 1).natDegree := natDegree_mul_le
      _ ≤ g := by rw [h1, add_zero]; exact exists_weighted_homogeneous_monic_relation.2 _
  have h_loc_17063 : ∀ i j,
      (sylvester P (derivative P) P.natDegree (P.natDegree - 1) i j).natDegree ≤ g := by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
                · exact h_loc_13041 _
                · simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
                 · exact exists_weighted_homogeneous_monic_relation.2 _
                 · simp
  rw [discr_eq_signed_resultant hm hpos]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : F[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 by
    rcases neg_one_pow_eq_or F[X] (P.natDegree * (P.natDegree - 1) / 2) with h | h <;> simp [h],
    zero_add]
  refine (nat_degree_det_le_card_mul _ h_loc_17063).trans ?_
  rw [Fintype.card_fin]
  have hn := exists_weighted_homogeneous_monic_relation.1
  calc (P.natDegree + (P.natDegree - 1)) * g ≤ (2 * g) * g := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * g ^ 2 := by ring

end Discriminant

section DifferentialCoordinateSystem

private def indexed_auxiliary_polynomial_3 (n g i : ℕ) : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ :=
  if h : i < n then
    ∑ j : Fin (g + 1), MvPolynomial.X (some (⟨i, h⟩, j)) * MvPolynomial.X none ^ (j : ℕ)
  else if i = n then 1 else 0

private def specialize_coordinate (n g : ℕ) : (MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ)[X] :=
  ∑ i ∈ Finset.range (n + 1), C (indexed_auxiliary_polynomial_3 n g i) * X ^ i

private lemma genus_polynomial_coeff (n g i : ℕ) : (specialize_coordinate n g).coeff i = indexed_auxiliary_polynomial_3 n g i := by
  simp only [specialize_coordinate, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · unfold indexed_auxiliary_polynomial_3
    simp only [show ¬ i < n by omega, show i ≠ n by omega, dite_false, ite_false]

private def specialization_hom_1 {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ →+* F[X] :=
  (Polynomial.mapRingHom (MvPolynomial.aeval z).toRingHom).comp
    (MvPolynomial.optionEquivLeft ℤ (Fin n × Fin (g + 1))).toAlgHom.toRingHom

private lemma specialize_some_variable {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F)
    (c : Fin n × Fin (g + 1)) : specialization_hom_1 n g z (MvPolynomial.X (some c)) = C (z c) := by
  simp [specialization_hom_1, MvPolynomial.optionEquivLeft_X_some]

private lemma specialize_none_variable {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    specialization_hom_1 n g z (MvPolynomial.X none) = X := by
  simp [specialization_hom_1, MvPolynomial.optionEquivLeft_X_none]

private lemma map_generic_polynomial {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hg : ∀ i, (P.coeff i).natDegree ≤ g) :
    (specialize_coordinate P.natDegree g).map (specialization_hom_1 P.natDegree g fun c => (P.coeff c.1).coeff c.2) = P := by
  ext1 i
  rw [coeff_map, genus_polynomial_coeff]
  unfold indexed_auxiliary_polynomial_3
  split_ifs with h1 h2
  · simp only [map_sum, map_mul, map_pow, specialize_some_variable, specialize_none_variable]
    conv_rhs => rw [(P.coeff i).as_sum_range' (g + 1) (Nat.lt_succ_of_le (hg i))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  · subst h2
    rw [map_one, hm.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end DifferentialCoordinateSystem

section h_arg_9183
variable {σ : Type}

private lemma bounded_sylvester_entry {b : ℕ} (f h : (MvPolynomial σ ℤ)[X]) (m k : ℕ)
    (hf : ∀ i, Bounded_1 b (f.coeff i)) (hh : ∀ i, Bounded_1 b (h.coeff i)) :
    ∀ i j, Bounded_1 b (sylvester f h m k i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hh _, bounded_zero_1 _]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hf _, bounded_zero_1 _]

end h_arg_9183

section h_arg_1845

private lemma bounded_auxiliary_polynomial (n g i : ℕ) : Bounded_1 (2 * g + 2) (indexed_auxiliary_polynomial_3 n g i) := by
  unfold indexed_auxiliary_polynomial_3
  split_ifs with h1 h2
  · have := bounded_sum_of_card_le_pow_two Finset.univ _ fun (j : Fin (g + 1)) _ =>
      effective_form_bound_mono (show 1 + (j : ℕ) * 1 ≤ g + 1 by omega)
        (mv_polynomial_mul_bounded_add (degree_coeff_bound_variable (σ := Option (Fin n × Fin (g + 1))) (some ((⟨i, h1⟩ : Fin n), j)))
          (bounded_pow_1 (degree_coeff_bound_variable none) (j : ℕ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact effective_form_bound_mono (by omega) this
  · have := bounded_int_const (σ := Option (Fin n × Fin (g + 1))) (g := 0) 1 (by simp)
    rw [map_one] at this
    exact effective_form_bound_mono (by omega) this
  · exact bounded_zero_1 _

private lemma generic_derivative_coeff_bounded (n g i : ℕ) (hn : n ≤ g) :
    Bounded_1 (3 * g + 2) ((derivative (specialize_coordinate n g)).coeff i) := by
  rw [coeff_derivative, genus_polynomial_coeff]
  by_cases hi : i + 1 ≤ n
  · have hc : ((i : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ) + 1) =
        MvPolynomial.C ((i : ℤ) + 1) := by simp
    have habs : ((i : ℤ) + 1).natAbs ≤ 2 ^ g := by
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact (show i + 1 ≤ g by omega).trans Nat.lt_two_pow_self.le
    rw [hc]
    exact effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add (bounded_auxiliary_polynomial n g (i + 1)) (bounded_int_const _ habs))
  · have : indexed_auxiliary_polynomial_3 n g (i + 1) = 0 := by
      unfold indexed_auxiliary_polynomial_3
      simp only [show ¬ i + 1 < n by omega, show i + 1 ≠ n by omega, dite_false, ite_false]
    rw [this, zero_mul]
    exact bounded_zero_1 _

variable {F : Type} [Field F] [NumberField F]

private lemma lie_word_height_nonneg (P : F[X][X]) : 0 ≤ height_1 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

private lemma coeff_height_le_binary_height (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height_1 P := by
  unfold height_1
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (fun _ _ => ht_nonneg_of_number_field _) hj
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _) hi
    · rw [notMem_support_iff.mp hj, height_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _
  · rw [notMem_support_iff.mp hi, coeff_zero, height_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

private lemma discr_height_estimate {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (exists_weighted_homogeneous_monic_relation : DegreeLe_1 P g) (hH : height_1 P ≤ H) (j : ℕ) :
    ht (P.discr.coeff j) ≤ has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) * (g * (g + 1) * H + 1) := by
  set n := P.natDegree with hn
  set z : Fin n × Fin (g + 1) → F := fun c => (P.coeff c.1).coeff c.2
  have hP' : (specialize_coordinate n g).map (specialization_hom_1 n g z) = P := map_generic_polynomial hm exists_weighted_homogeneous_monic_relation.2
  set Dg := resultant (specialize_coordinate n g) (derivative (specialize_coordinate n g)) n (n - 1)
  have hres : resultant P (derivative P) n (n - 1) = specialization_hom_1 n g z Dg := by
    conv_lhs => rw [← hP']
    rw [derivative_map, resultant_map_map]
  have noe_100 : Bounded_1 (2 * g * (5 * g + 2)) Dg := by
    have := bounded_det_2 _ (bounded_sylvester_entry (b := 3 * g + 2) (specialize_coordinate n g)
      (derivative (specialize_coordinate n g)) n (n - 1)
      (fun i => effective_form_bound_mono (g := 2 * g + 2) (by omega)
        (by rw [genus_polynomial_coeff]; exact bounded_auxiliary_polynomial n g i))
      (fun i => generic_derivative_coeff_bounded n g i exists_weighted_homogeneous_monic_relation.1))
    rw [Fintype.card_fin] at this
    refine effective_form_bound_mono ?_ this
    have := exists_weighted_homogeneous_monic_relation.1
    calc (n + (n - 1)) * (3 * g + 2 + (n + (n - 1))) ≤ (2 * g) * (3 * g + 2 + 2 * g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * g * (5 * g + 2) := by ring
  have hcoeff : (specialization_hom_1 n g z Dg).coeff j =
      MvPolynomial.aeval z ((MvPolynomial.optionEquivLeft ℤ _ Dg).coeff j) := by
    simp [specialization_hom_1]
  have h_ne_zero_173 : 0 ≤ H := (lie_word_height_nonneg P).trans hH
  have hz : ∑ c, ht (z c) ≤ g * (g + 1) * H := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin n × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => (coeff_height_le_binary_height P _ _).trans hH
      _ = (n : ℝ) * (g + 1) * H := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ g * (g + 1) * H := by gcongr; exact_mod_cast exists_weighted_homogeneous_monic_relation.1
  have h_loc_25190 : ∀ q : F[X], ht (((-1 : F[X]) ^ (n * (n - 1) / 2) * q).coeff j) = ht (q.coeff j) := by
    intro q
    rcases neg_one_pow_eq_or F[X] (n * (n - 1) / 2) with h | h <;> simp [h, height_neg]
  rw [discr_eq_signed_resultant hm hpos, hres, h_loc_25190, hcoeff]
  refine (height_aeval_le_1 (bounded_option_coeff_1 Dg noe_100 j) z).trans ?_
  gcongr

end h_arg_1845

section Constants

private lemma genus_lift_bound {G G' : ℕ → ℕ} (hL : Lift G G') {g : ℕ} (hg : 1 ≤ g) :
    has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G' g ∧
    has_equivariant_lift.arithmetic_size_bound (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
      ((2 * g ^ 2 + 1) * (has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
        ≤ G' g := by
  have hG := hL.1
  have lv : ∀ {i j x : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
  have mem_of_coordinate_extension : (g + 2) ^ 3 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have exi_138 : 10 * g ^ 2 + 4 * g + 2 ≤ G^[1] g := by
    refine le_trans ?_ mem_of_coordinate_extension
    have : ((10 * g ^ 2 + 4 * g + 2 : ℕ) : ℤ) ≤ (((g + 2) ^ 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg ((g : ℤ) - 2))]
    exact_mod_cast this
  have p1 : ∀ x, x ≤ 10 * g ^ 2 + 4 * g + 2 → x ≤ G^[1] g := fun x hx => hx.trans exi_138
  have one : ∀ i, 1 ≤ G^[i] g := fun i => hg.trans (hG.le_iterate_of_growth i g)
  have cc : ∀ {i n b : ℕ}, n + 1 ≤ G^[i] g → n * b + n + 1 ≤ G^[i] g →
      has_equivariant_lift.arithmetic_size_bound n b ≤ G^[i + 2] g := by
    intro i n b h1 h2
    unfold has_equivariant_lift.arithmetic_size_bound
    exact hG.mat_101 (hG.factorial_mul_exp_pow_le h1) (hG.two_pow_succ_le_of_scale_separation h2)
  have hc1 : has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) ≤ G^[3] g :=
    cc (p1 _ (by nlinarith)) (p1 _ (by nlinarith))
  have hK1 : has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G^[4] g :=
    hG.mat_101 hc1 (lv (p1 _ (by nlinarith)) (by norm_num))
  have hN1 : 2 * (2 * g ^ 2) + 1 + 1 ≤ G^[1] g := p1 _ (by nlinarith)
  have hNN : (2 * (2 * g ^ 2) + 1) * (2 * (2 * g ^ 2) + 1) + (2 * (2 * g ^ 2) + 1) + 1 ≤
      G^[2] g :=
    le_trans (by nlinarith) (hG.mat_101 hN1 hN1)
  have finite_group_eq : has_equivariant_lift.arithmetic_size_bound (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) ≤ G^[4] g :=
    cc (lv hN1 (by norm_num)) hNN
  have h5 : (2 * g ^ 2 + 1) * (has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) ≤
      G^[5] g :=
    hG.mat_101 (lv (p1 _ (by nlinarith)) (by norm_num)) hK1
  have abv_100 := hG.lev_100 h5 (one 5)
  have h7 := hG.mat_101 (lv finite_group_eq (by norm_num)) abv_100
  exact ⟨(lv hK1 (by norm_num)).trans (hL.2 g), (lv h7 (by norm_num)).trans (hL.2 g)⟩

end Constants

theorem discriminant_valuation_bound : number_field_valuation_of_lift := by
  intro G G' hL F K _ _ _ _ P t y g H hP hm exists_weighted_homogeneous_monic_relation hH
  classical
  have hpos := hP.natDegree_pos
  have hg : 1 ≤ g := hpos.trans_le exists_weighted_homogeneous_monic_relation.1
  have h_ne_zero_173 : 0 ≤ H := (lie_word_height_nonneg P).trans hH
  have hΔ := discr_ne_zero_of_integral_family hP hm
  have hD := degree_discr_le hm hpos exists_weighted_homogeneous_monic_relation
  obtain ⟨hK1, hK2⟩ := genus_lift_bound hL hg
  have hc0 : (0 : ℝ) ≤ has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) := by positivity
  have hcoeff : ∀ j, ht (P.discr.coeff j) ≤
      ((has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
    intro j
    refine (discr_height_estimate hm hpos exists_weighted_homogeneous_monic_relation hH j).trans ?_
    push_cast
    nlinarith [mul_nonneg hc0 h_ne_zero_173, mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ g * (g + 1))]
  refine ⟨hΔ, hD, fun j => (hcoeff j).trans ?_, radical P.discr, squarefree_radical,
    radical_dvd_self, dvd_radical_pow_nat_degree _ _ hΔ rfl, fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) (by linarith)
  · refine (arithmetic_size_estimate P.discr hΔ hD hcoeff j).trans ?_
    have h2 : ((has_equivariant_lift.arithmetic_size_bound (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
        ((2 * g ^ 2 + 1) * (has_equivariant_lift.arithmetic_size_bound 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
          : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hK2
    have finite_group_eq : (0 : ℝ) ≤ has_equivariant_lift.arithmetic_size_bound (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) := by
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    push_cast
    nlinarith [mul_nonneg finite_group_eq h_ne_zero_173]

end Corollaries_1.Curves_1
