module

public import P.BoundedMonicRelationAfterScaling_M36190
public import P.AevalScaledAlgebraMapOfHomogeneous_M18535
public import P.AevalComponentEqMonomial_M84355
public import P.AlgOfSizeMapOfInjective_M79960
public import P.IntegralPolynomialConeCriterion_M82347
public import P.EffectiveFormBoundedMono_M82996
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 Fintype

namespace framed_cone_existence

theorem aeval_option_algebra_map {τ K L : Type} [CommRing K] [CommRing L] [Algebra K L] {y : τ → K} {x : K}
    {g : ℕ} (Z : L) (hx : Alg_102 g y x) :
    Alg_102 g (fun o : Option τ => o.elim Z fun i => algebraMap K L (y i)) (algebraMap K L x) := by
  obtain ⟨H, hH, hb, wed_100⟩ := hx
  refine ⟨rename (Option.map some) H, fun h => hH ?_, (bombieri_lang_height_conjecture_holds_1 _ _ g g H H).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact rename_injective _ (Option.map_injective (Option.some_injective _)) (by simpa using h)
  · rw [aeval_rename]
    have hc : ((fun o : Option (Option τ) => o.elim (algebraMap K L x) fun o =>
        o.elim Z fun i => algebraMap K L (y i)) ∘ Option.map some) =
        (algebraMap K L) ∘ (fun o : Option τ => o.elim x y) := by
      funext o; cases o <;> rfl
    rw [hc]
    have h1 := MvPolynomial.eval₂_comp_left (algebraMap K L) (algebraMap ℤ K) (fun o : Option τ => o.elim x y) H
    have h2 : (algebraMap K L).comp (algebraMap ℤ K) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h2] at h1
    change eval₂ (algebraMap ℤ L) _ H = 0
    rw [← h1]
    change algebraMap K L (aeval (fun o : Option τ => o.elim x y) H) = 0
    rw [wed_100, map_zero]

theorem integral_over_adjoined_generators {L : Type} [Field L] [CharZero L] {r : ℕ} (t : Fin r → L)
    (W : Polynomial (MvPolynomial (Fin r) ℤ)) (hW : W.Monic) (z : L) (hz : W.eval₂ (aeval t).toRingHom z = 0) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)) z := by
  let S := Algebra.adjoin (gen (Empty.elim : Empty → L)) (Set.range t)
  let φ : MvPolynomial (Fin r) ℤ →+* S :=
    (aeval fun j => (⟨t j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S)).toRingHom
  have hφ : (algebraMap S L).comp φ = (aeval t).toRingHom := MvPolynomial.ringHom_ext (fun _ => by simp)
    (fun j => by simp [φ])
  refine ⟨W.map φ, hW.map φ, ?_⟩
  rw [Polynomial.eval₂_map, hφ, hz]

theorem alg_of_size_normalized_eval {G : ℕ → ℕ} (h_loc_22492 : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {ι : Type} (v : ι → E.K) {g : ℕ}
    (wed_100 : ∀ o, Alg_102 g E.y (v o)) (p : MvPolynomial ι ℤ) (hp : Bounded_1 g p) :
    Alg_102 (G g) E.y (aeval v p) := by
  refine (h_loc_22492 E g ι).1 v _ wed_100 ⟨p, 1, hp, ?_, by simp, by simp⟩
  simpa using bounded_constant_polynomial_1 (σ := ι) (g := g) 1 (by simp [Nat.one_le_two_pow])

theorem framed_cone_of_growth_duality (hA : integral_polynomial_condition_3) (hB : bounded_monic_relation_after_scaling) (hC : integral_polynomial_relation)
    (hD : integral_polynomial_bound_1) {G : ℕ → ℕ} (hG : Num_100 G) (hT : w_arith.AbelianHeights_1.GradedOperatorExpansion.GrowthDualityHypotheses G) (E : FinitelyIndexedField) (s ρ : ℕ)
    {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι)
    (T : E.τ → α) (hw : E.Inv_100 s w) (hcard : card α + card β + ρ ≤ s) (h_mem_1135 : w ∘ θ ∘ T = E.y)
    (bounded_field_representation_one : ∃ a, w (θ a) = 1) (hu : w ∘ u ≠ 0) (L : Type) [Field L] [CharZero L] [Algebra E.K L] (Z : L)
    (int_109 : Transcendental E.K Z) : ∃ n, Nonempty (Cone (G^[99 ^ 2] s) ρ w θ u Z n) := by
  classical
  obtain ⟨a₀, ha₀⟩ := bounded_field_representation_one
  obtain ⟨⟨⟨-, h_loc_22492, -, derivation_mem_2, har_101, -, -, -, -, -, hInt, -⟩, -⟩, -, -, h_le_7064, hPL, -⟩ := id hT
  obtain ⟨i₀, hi₀⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨hind, hbasis⟩ := hA E L Z int_109
  let E' : FinitelyIndexedField := FinitelyIndexedField.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i)) hind
  set lt : Option ι → L := derivation_minor_term Z w with hlt
  have hs1 : 1 ≤ s := by have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
  have h_loc_24867 : ∀ o, Alg_102 s E'.y (lt o) := by
    rintro (_ | l)
    · exact alg_111 hs1 (alg_106 E'.y none)
    · exact aeval_option_algebra_map Z (hw.2.2 l)
  have hX1 : ∀ o : Option ι, Bounded_1 1 (X o : MvPolynomial (Option ι) ℤ) := fun o =>
    (bombieri_lang_height_conjecture_holds_1 (Option ι) (Option ι) 1 1 0 0).2.2.1 o
  have h_loc_20640 : ∀ g : ℕ, Bounded_1 g (1 : MvPolynomial (Option ι) ℤ) := fun g => by
    simpa using bounded_constant_polynomial_1 (σ := Option ι) (g := g) 1 (by simp [Nat.one_le_two_pow])
  set pr : β × α × α → L := exists_homogeneous_tensor_poly ρ θ u lt with hpr
  set sp : β × α × α → MvPolynomial (Option ι) ℤ := exists_homogeneous_tensor_poly ρ θ u (X : Option ι → MvPolynomial (Option ι) ℤ)
    with h_arg_4480
  have commuting_matrix_polynomial_relation : ∀ q, Bounded_1 (s + 3) (sp q) := fun q =>
    effective_form_bounded_mono_1 (by omega) (bounded_mul_of_bounded_1 (bounded_mul_of_bounded_1 (bounded_mul_of_bounded_1 (hX1 _) (hX1 _))
      (mv_polynomial_bounded_pow (hX1 _) ρ)) (hX1 _))
  have h_loc_21829 : ∀ q, aeval lt (sp q) = pr q := fun q => by simp [h_arg_4480, hpr, exists_homogeneous_tensor_poly]
  set tripotent_period_estimate : Option ι → MvPolynomial (Option ι) ℤ := fun o => o.elim (X none) fun l => X none * X (some l)
    with h_arg_13104
  have h_loc_7683 : ∀ o, Bounded_1 (s + 3) (tripotent_period_estimate o) := by
    rintro (_ | l)
    · exact effective_form_bounded_mono_1 (by omega) (hX1 none)
    · exact effective_form_bounded_mono_1 (by omega) (bounded_mul_of_bounded_1 (hX1 none) (hX1 (some l)))
  set c : Option ι → E.K := fun o => o.elim 1 w with h_arg_3144
  set xs : Option ι → L := fun o => Z * algebraMap E.K (L) (c o) with h_arg_7608
  have h_loc_19658 : ∀ o, aeval lt (tripotent_period_estimate o) = xs o := by
    rintro (_ | l) <;> simp [h_arg_13104, h_arg_7608, h_arg_3144, hlt, derivation_minor_term]
  have h_loc_15797 : ∀ o, Alg_102 (s + 3) E'.y (lt o) := fun o => alg_111 (by omega) (h_loc_24867 o)
  have hquot : ∀ (p : MvPolynomial (Option ι) ℤ), Bounded_1 (s + 3) p → Alg_102 (G (s + 3)) E'.y (aeval lt p) :=
    fun p hp => alg_of_size_normalized_eval h_loc_22492 E' lt h_loc_15797 p hp
  set g1 := G^[4] s with hg1
  have h_le_2255 : G (s + 3) ≤ g1 := Num_100.apply_le_iterate_succ hG (i := 3) (Num_100.add_le_iterate_succ_of_le_iterate_2 hG 3 s)
  have h_le_8156 : s ≤ g1 := Num_100.le_iterate_of_growth hG 4 s
  have h_le_3059 : Fintype.card E'.τ ≤ g1 := by
    change Fintype.card (Option E.τ) ≤ g1
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.1).trans ((Num_100.add_le_iterate_succ_of_le_iterate_2 hG 1 s).trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl))
  have h_le_1877 : Fintype.card (β × α × α) ≤ g1 := by
    rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
    have h1 : Fintype.card β * Fintype.card α ≤ G^[1] s :=
      Num_100.mat_101 hG (i := 0) (by simp; omega) (by simp; omega)
    have h2 : Fintype.card β * Fintype.card α * Fintype.card α ≤ G^[2] s :=
      Num_100.mat_101 hG h1 (by have := Num_100.le_iterate_of_growth hG 1 s; omega)
    exact h2.trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl)
  have h_loc_8869 : Fintype.card (Option ι) ≤ g1 := by
    rw [Fintype.card_option]
    exact (Nat.succ_le_succ hw.2.1).trans ((Num_100.add_le_iterate_succ_of_le_iterate_2 hG 1 s).trans (Num_100.iterate_le_size_add_mul hG (by norm_num) le_rfl))
  have h_loc_19904 : E'.Inv_100 g1 pr := ⟨h_le_3059, h_le_1877, fun q => alg_111 h_le_2255 (by rw [← h_loc_21829]; exact hquot _ (commuting_matrix_polynomial_relation q))⟩
  have h_le_7225 : ∀ k, g1 ≤ k → E'.Inv_100 k xs := fun k hk => ⟨h_le_3059.trans hk, h_loc_8869.trans hk, fun o =>
    alg_111 (h_le_2255.trans hk) (by rw [← h_loc_19658]; exact hquot _ (h_loc_7683 o))⟩
  obtain ⟨r, ℓ, hℓ, h_loc_6618, h_arg_3796, h_arg_5537⟩ := h_le_7064 E' g1 Empty (β × α × α) Empty.elim pr
    ⟨h_le_3059, by simp, fun e => e.elim⟩ h_loc_19904
  set t : Fin r → L := fun k => ∑ q, (ℓ k q : L) * pr q with ht
  have h_loc_23521 : AlgebraicIndependent ℚ t := algebraic_independent_rat_of_empty_gen h_arg_3796
  have h_loc_19599 : pr (i₀, a₀, a₀) = Z * algebraMap E.K (L) (w (u i₀)) := by
    simp [hpr, exists_homogeneous_tensor_poly, hlt, derivation_minor_term, ha₀]
  have h_loc_14774 : ∀ i, pr (i₀, a₀, T i) =
      Z * algebraMap E.K (L) (w (u i₀)) * algebraMap E.K (L) (E.y i) := by
    intro i
    have h : w (θ (T i)) = E.y i := congrFun h_mem_1135 i
    simp [hpr, exists_homogeneous_tensor_poly, hlt, derivation_minor_term, ha₀, h]
  obtain ⟨rea_104, h_arg_13127, h_arg_14791⟩ := hbasis s ι w (u i₀) r t (fun l => hw.2.2 l) hi₀ h_loc_23521
    (by rw [← h_loc_19599]; exact h_arg_5537 _) (fun i => by rw [← h_loc_14774]; exact h_arg_5537 _)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  set a : Fin (n + 2) → E.K := fun j => ∑ q, (ℓ j q : E.K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2))
    with h_arg_1638
  have global_bound_of_local_estimates : t = fun j => Z * algebraMap E.K L (a j) := by
    funext j
    simp only [ht, h_arg_1638, hpr, exists_homogeneous_tensor_poly, hlt, derivation_minor_term, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Option.elim]
    ring
  have h_loc_16291 : AlgebraicIndependent ℚ (fun j => Z * algebraMap E.K L (a j)) := global_bound_of_local_estimates ▸ h_loc_23521
  have h_loc_4679 : ∀ o, IsAlgebraic (gen t) (xs o) := by
    rintro (_ | l)
    · simpa [h_arg_7608, h_arg_3144] using h_arg_13127
    · exact h_arg_14791 l
  have h_loc_2456 : ∀ o, ∃ (e : ℕ) (h : MvPolynomial (Fin (n + 2)) ℤ) (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      e ≤ G (G g1) ∧ h.IsHomogeneous e ∧ Bounded_1 (G (G g1)) h ∧ aeval t h ≠ 0 ∧ W.Monic ∧
        height_polynomial_bound ((G (G g1) + 1) ^ 2) W ∧ W.eval₂ (aeval t).toRingHom (aeval t h * xs o) = 0 := by
    intro o
    have hnot : ¬ AlgebraicIndependent (gen t) fun _ : Unit => xs o := by
      rw [algebraicIndependent_unique_type_iff]
      exact fun h => h (h_loc_4679 o)
    obtain ⟨P, hPb, hP0, i, hPi⟩ := derivation_mem_2 E' (G g1) (Fin (n + 2)) Unit t (fun _ => xs o) h_loc_6618
      ⟨h_loc_6618.1, by rw [Fintype.card_unit]; have := Num_100.weight_lt_of_boundary_bound hG g1; omega, fun _ => ((h_le_7225 (G g1) (Num_100.weight_lt_of_boundary_bound hG g1).le).2.2 o)⟩ hnot
    cases i
    rw [global_bound_of_local_estimates] at hP0 hPi ⊢
    exact hB E.K L Z int_109 (n + 2) (G (G g1)) a (c o) P h_loc_16291 hPb hP0 hPi
  choose e h W he hhom h_loc_13043 log_height_linear_family h_loc_23711 h_le_6269 hWr using h_loc_2456
  set d : MvPolynomial (Fin (n + 2)) ℤ := ∏ o, h o with h_arg_11332
  set exists_valuation_witnesses : ℕ := ∑ o, e o with h_arg_14678
  have h_loc_9182 : d.IsHomogeneous exists_valuation_witnesses := IsHomogeneous.prod _ _ _ fun o _ => hhom o
  have has_matrix_derivative_at_ratio : aeval t d ≠ 0 := by
    rw [h_arg_11332, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun o _ => log_height_linear_family o
  set cof : Option ι → MvPolynomial (Fin (n + 2)) ℤ := fun o => ∏ o' ∈ Finset.univ.erase o, h o' with h_loc_11972
  have h_loc_15123 : ∀ o, d = cof o * h o := fun o => (Finset.prod_erase_mul _ _ (Finset.mem_univ o)).symm
  set x' : Option ι → L := fun o => aeval t d * xs o with hx'
  have hQ : ∀ o, ((W o).scaleRoots (cof o)).Monic ∧
      ((W o).scaleRoots (cof o)).eval₂ (aeval t).toRingHom (x' o) = 0 := by
    intro o
    refine ⟨(Polynomial.monic_scaleRoots_iff _).2 (h_loc_23711 o), ?_⟩
    have h1 := Polynomial.scaleRoots_eval₂_mul (p := W o) (aeval t).toRingHom (aeval t (h o) * xs o) (cof o)
    rw [hWr o, mul_zero] at h1
    have h2 : x' o = (aeval t).toRingHom (cof o) * (aeval t (h o) * xs o) := by
      simp only [hx', AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [h_loc_15123 o, map_mul, mul_assoc]
    rw [h2, h1]
  obtain ⟨nn, hnn, hprim⟩ := hPL E' (G g1) (Fin (n + 2)) (Option ι) t xs h_loc_6618
    (h_le_7225 (G g1) (Num_100.weight_lt_of_boundary_bound hG g1).le) h_loc_4679
  obtain ⟨F, h_monic_9, h_arg_7244⟩ := exists_monic_polynomial_factor h_loc_23521 x' nn (fun o => (W o).scaleRoots (cof o))
    (fun o => (hQ o).1) (fun o => (hQ o).2)
  set y : L := ∑ o, (nn o : L) * x' o with hy
  have h_loc_16072 : y = aeval t d * ∑ o, (nn o : L) * xs o := by
    rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_; simp only [hx']; ring
  set b : E.K := aeval a d * ∑ o, (nn o : E.K) * c o with hb
  have hyb : y = Z ^ (exists_valuation_witnesses + 1) * algebraMap E.K L b := by
    rw [h_loc_16072, global_bound_of_local_estimates, bounded_monic_relation_after_scaling.aeval_scaled_algebra_map_of_homogeneous h_loc_9182 Z a, hb, map_mul, map_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [h_arg_7608, map_mul, map_intCast]
    ring
  have h_loc_5003 := hC E.K L Z int_109 (n + 2) (exists_valuation_witnesses + 1) a b F h_monic_9 (by intro P; rw [← hyb, ← global_bound_of_local_estimates]; exact h_arg_7244 P)
  obtain ⟨N, TupleClosureAxioms, lie_103, h_le_6503, h_loc_2631⟩ := siegel_family_bound_of_prime_window hG hInt har_101 E' (G g1) (n + 2) t h_loc_6618 pr
    (h_le_1877.trans (Num_100.weight_lt_of_boundary_bound hG g1).le) (fun q => alg_111 (Num_100.weight_lt_of_boundary_bound hG g1).le (h_loc_19904.2.2 q)) h_arg_5537
  set sum_range_mul_projector : Fin (n + 2) → MvPolynomial (Option ι) ℤ := fun j => ∑ q, C (ℓ j q) * sp q with hfp
  have h_loc_2865 : ∀ j, aeval lt (sum_range_mul_projector j) = t j := fun j => by simp [hfp, ht, h_loc_21829, map_sum]
  set Y : MvPolynomial (Option ι) ℤ := aeval sum_range_mul_projector d * ∑ o, C (nn o : ℤ) * tripotent_period_estimate o with hY
  have hcomp : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval lt (aeval sum_range_mul_projector p) = aeval t p := fun p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i => aeval lt (sum_range_mul_projector i)) = t from funext h_loc_2865]
  have h_loc_2056 : aeval lt Y = y := by
    rw [hY, map_mul, hcomp, h_loc_16072, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [map_mul, h_loc_19658]
    simp
  have hgen : ∀ p : MvPolynomial (Fin (n + 2)) ℤ, aeval t p ∈ gen t := fun p => by
    induction p using MvPolynomial.induction_on with
    | C m => simpa using intCast_mem (gen t) m
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)
  have h_mem_2510 : ∀ o, lt o ∈ IntermediateField.adjoin (gen t) {y} := by
    have hdm : aeval t d ∈ IntermediateField.adjoin (gen t) {y} :=
      IntermediateField.algebraMap_mem _ (⟨aeval t d, hgen d⟩ : gen t)
    have theta_pos_1 : ∑ o, (nn o : L) * xs o ∈ IntermediateField.adjoin (gen t) {y} := by
      have : ∑ o, (nn o : L) * xs o = y / aeval t d := by rw [h_loc_16072]; field_simp
      rw [this]
      exact div_mem (IntermediateField.mem_adjoin_simple_self _ _) hdm
    have hle := (IntermediateField.adjoin_simple_le_iff).2 theta_pos_1
    have h_mem_1832 : ∀ o, xs o ∈ IntermediateField.adjoin (gen t) {y} := fun o => hle (hprim o)
    rintro (_ | l)
    · simpa [h_arg_7608, h_arg_3144, hlt, derivation_minor_term] using h_mem_1832 none
    · have : lt (some l) = xs (some l) / xs none := by
        simp only [h_arg_7608, h_arg_3144, hlt, derivation_minor_term, Option.elim, map_one, mul_one]
        field_simp [int_109.ne_zero]
      rw [this]
      exact div_mem (h_mem_1832 _) (h_mem_1832 _)
  have it : ∀ k, G (G^[k] s) = G^[k + 1] s := fun k => (Function.iterate_succ_apply' G k s).symm
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun hx hij => Num_100.up hG hx hij
  have nonarchimedean_sum_le_of_forall_le_1 : ∀ k, s ≤ G^[k] s := fun k => Num_100.le_iterate_of_growth hG k s
  have mul_vec_eq_zero_of_det_ne_zero : s + 3 ≤ G^[3] s := Num_100.add_le_iterate_succ_of_le_iterate_2 hG 3 s
  have continuous_matrix_eq : G g1 = G^[5] s := it 4
  have differential_eq : G (G g1) = G^[6] s := by rw [continuous_matrix_eq, it]
  have h_loc_23695 : ∀ j, Bounded_1 (G^[7] s) (sum_range_mul_projector j) := fun j => by
    have h_loc_5629 : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded_1 (G^[5] s + (s + 3)) (C (ℓ j q) * sp q) :=
      fun q _ => bounded_mul_of_bounded_1 (bounded_constant_polynomial_1 _ ((hℓ j q).trans (by rw [continuous_matrix_eq]; exact Nat.lt_two_pow_self.le))) (commuting_matrix_polynomial_relation q)
    refine effective_form_bounded_mono_1 ?_ (bounded_sum_and_prod_1 Finset.univ _ h_loc_5629).1
    rw [Finset.card_univ]
    exact Num_100.lev_100 hG (Num_100.lev_100 hG (i := 5) le_rfl (up mul_vec_eq_zero_of_det_ne_zero (by norm_num))) (up h_le_1877 (by norm_num))
  have hdb : Bounded_1 (G^[7] s) d := by
    refine effective_form_bounded_mono_1 ?_ (bounded_sum_and_prod_1 Finset.univ h fun o _ => h_loc_13043 o).2
    rw [Finset.card_univ, differential_eq]
    exact Num_100.mat_101 hG (up h_loc_8869 (by norm_num)) le_rfl
  have h_loc_1058 : Bounded_1 (G^[9] s) (aeval sum_range_mul_projector d) := by
    refine effective_form_bounded_mono_1 ?_ ((bombieri_lang_height_conjecture_holds_1 (Fin (n + 2)) (Option ι) (G^[7] s) (G^[7] s) d 0).2.2.2.2.2.2.2.2.2.2.2.1
      hdb sum_range_mul_projector h_loc_23695)
    exact Num_100.lev_100 hG (i := 8) (up le_rfl (by norm_num)) (Num_100.mat_101 hG le_rfl le_rfl)
  have qua_113 : Bounded_1 (G^[8] s) (∑ o, C (nn o : ℤ) * tripotent_period_estimate o) := by
    have h_loc_5629 : ∀ o ∈ (Finset.univ : Finset (Option ι)), Bounded_1 (G^[6] s + (s + 3)) (C (nn o : ℤ) * tripotent_period_estimate o) :=
      fun o _ => bounded_mul_of_bounded_1 (bounded_constant_polynomial_1 _ ((hnn o).trans (by rw [differential_eq]; exact Nat.lt_two_pow_self.le))) (h_loc_7683 o)
    refine effective_form_bounded_mono_1 ?_ (bounded_sum_and_prod_1 Finset.univ _ h_loc_5629).1
    rw [Finset.card_univ]
    exact Num_100.lev_100 hG (Num_100.lev_100 hG (i := 6) le_rfl (up mul_vec_eq_zero_of_det_ne_zero (by norm_num))) (up h_loc_8869 (by norm_num))
  have h_le_854 : Bounded_1 (G^[10] s) Y :=
    effective_form_bounded_mono_1 (Num_100.lev_100 hG (i := 9) le_rfl (up le_rfl (by norm_num))) (bounded_mul_of_bounded_1 h_loc_1058 qua_113)
  have h_le_3442 : Alg_102 (G^[11] s) E'.y y := by
    rw [← h_loc_2056, ← it]
    exact alg_of_size_normalized_eval h_loc_22492 E' lt (fun o => alg_111 (nonarchimedean_sum_le_of_forall_le_1 10) (h_loc_24867 o)) Y h_le_854
  have h_loc_4086 : E'.Inv_100 (G^[11] s) t := FinitelyIndexedField.Inv_100.mono' h_loc_6618 (by rw [continuous_matrix_eq]; exact up le_rfl (by norm_num))
  have h_loc_2761 := integral_over_adjoined_generators t F h_monic_9 y ((h_arg_7244 F).2 dvd_rfl)
  have h_ne_zero_193 : height_polynomial_bound (G^[51] s) F := by
    have := hD G hG hT E' (G^[11] s) (n + 2) t y h_loc_4086 h_loc_23521 h_le_3442 h_loc_2761 F h_monic_9 h_arg_7244
    rwa [← Function.iterate_add_apply] at this
  have hn : n + 2 ≤ G^[5] s := by have := h_loc_6618.2.1; simp only [Fintype.card_fin] at this; rwa [continuous_matrix_eq] at this
  have hed : exists_valuation_witnesses + 1 ≤ G^[8] s := by
    have h1 : exists_valuation_witnesses ≤ Fintype.card (Option ι) * G^[6] s := by
      rw [h_arg_14678, ← differential_eq]
      simpa [Finset.card_univ] using Finset.sum_le_card_nsmul Finset.univ e _ fun o _ => he o
    exact Num_100.lev_100 hG (h1.trans (Num_100.mat_101 hG (up h_loc_8869 (by norm_num)) le_rfl))
      (up (hs1.trans (nonarchimedean_sum_le_of_forall_le_1 0)) (by norm_num))
  have hN : N ≤ G^[14] s := by have := h_le_6503; rwa [continuous_matrix_eq, ← Function.iterate_add_apply] at this
  have h_loc_16000 : ∀ q, height_polynomial_bound (G^[14] s) (TupleClosureAxioms q) := fun q => by
    have := (h_loc_2631 q).2.1; rwa [continuous_matrix_eq, ← Function.iterate_add_apply] at this
  have toS : ∀ {x k : ℕ}, x ≤ G^[k] s → k ≤ 99 ^ 2 → x ≤ G^[99 ^ 2] s := fun hx hk => up hx hk
  have hsize : n + (exists_valuation_witnesses + 1) + N ≤ G^[99 ^ 2] s :=
    toS (Num_100.lev_100 hG (i := 14) (Num_100.lev_100 hG (i := 13) (up (i := 5) (by omega) (by norm_num))
      (up hed (by norm_num))) hN) (by norm_num)
  refine ⟨n, ⟨⟨exists_valuation_witnesses + 1, F, ℓ, N, y, Y, 1,
    ⟨hsize, height_bound_mono_2 (toS le_rfl (by norm_num)) h_ne_zero_193,
      fun j q => (hℓ j q).trans (toS (le_of_eq continuous_matrix_eq) (by norm_num)),
      effective_form_bounded_mono_1 (toS le_rfl (by norm_num)) h_le_854, bounded_constant_polynomial_1 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)⟩,
    ⟨Nat.succ_pos _, lie_103, by rw [map_one]; exact one_ne_zero⟩, h_monic_9, h_loc_5003, h_loc_23521, h_arg_7244,
    fun q => ⟨TupleClosureAxioms q, (h_loc_2631 q).1, height_bound_mono_2 (toS le_rfl (by norm_num)) (h_loc_16000 q), (h_loc_2631 q).2.2⟩,
    ⟨by rw [map_one, map_one, one_mul]; exact h_loc_2056.symm, h_mem_2510⟩⟩⟩⟩

public theorem framed_cone_of_polynomial_bounds (hA : integral_polynomial_condition_3) (hB : bounded_monic_relation_after_scaling) (hC : integral_polynomial_relation)
    (hD : integral_polynomial_bound_1) : framed_cone_existence := by
  intro G hG hT E s ρ ι α β _ _ _ _ w θ u T hw hcard h_mem_1135 bounded_field_representation_one hu
  obtain ⟨n, hn⟩ := framed_cone_of_growth_duality hA hB hC hD hG hT E s ρ w θ u T hw hcard h_mem_1135 bounded_field_representation_one hu
    (RatFunc E.K) RatFunc.X RatFunc.transcendental_X
  exact ⟨RatFunc E.K, inferInstance, inferInstance, inferInstance, RatFunc.X, n, RatFunc.transcendental_X, hn⟩


end framed_cone_existence

open framed_cone_existence in
public theorem exists_framed_cone : framed_cone_existence :=
  framed_cone_of_polynomial_bounds integral_polynomial_condition_holds_2 integral_polynomial_criterion_9 polynomial_cone_criterion integral_polynomial_cone_criterion

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_bound_of_relation_and_growth
