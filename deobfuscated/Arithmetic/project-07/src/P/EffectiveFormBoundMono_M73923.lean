module
public import P.Core_M77255
public import P.LogResidueNormNonneg_M96036

@[expose] public section

noncomputable section
namespace Corollaries_1.DifferentialMatrixModel
open NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds
open Corollaries_1.DifferentialMatrixModel.NumberFieldIdeal

namespace number_field_polynomial_system

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem degree_coeff_bound_variable {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : Bounded_1 g (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hg, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

theorem coordinate_ne_zero_of_not_exceptional {σ K : Type} [CommRing K] {e : ℕ} (he : 1 ≤ e) {t : σ → K}
    (h : ¬ Exceptional_1 e t) (i : σ) : t i ≠ 0 := fun h0 =>
  h ⟨X i, X_ne_zero i, degree_coeff_bound_variable he i, by simp [h0]⟩

theorem exceptional_mono_1 {σ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} (h : Exceptional_1 e t) (he : e ≤ e') :
    Exceptional_1 e' t :=
  h.elim fun H hH => ⟨H, hH.1, effective_form_bound_mono hH.2.1 he, hH.2.2⟩

theorem point_set_condition_mono {σ ν K : Type} [Field K] {N N' : ℕ} {T : Set ((σ ⊕ ν → K) × (σ → σ ⊕ ν → K))} (h : point_set_condition N T)
    (hN : N' ≤ N) : point_set_condition N' T :=
  fun H hH exists_weighted_homogeneous_monic_relation => h H hH (exists_weighted_homogeneous_monic_relation.trans hN)

theorem zero_family_coordinate_condition {Z K : Type} [Fintype Z] [Field K] (z : Z → K) :
    polynomial_coordinate_family_condition (Finset.univ : Finset Z) (0 : Z → MvPolynomial Z ℤ) z :=
  ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ wed_100 _ => funext fun l => wed_100 l (Finset.mem_univ l)⟩

def exponential_growth_recurrence (G : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => g + 3 * (g + 1) * g
  | k + 1 => 2 ^ G (exponential_growth_recurrence G g k) * G (exponential_growth_recurrence G g k)

theorem iterated_degree_bound_monotone {G : ℕ → ℕ} (hG : ∀ b, b < G b) (g : ℕ) : Monotone (exponential_growth_recurrence G g) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show exponential_growth_recurrence G g k ≤ 2 ^ G (exponential_growth_recurrence G g k) * G (exponential_growth_recurrence G g k)
  exact (hG _).le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

section Bounds
variable {G G' : ℕ → ℕ}

theorem iterate_degree_bound_le (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (blo_104 : theta_locus_at 1 G G') (g d : ℕ) :
    G^[99] (exponential_growth_recurrence G g g + d) ≤ G' (g + d) := by
  obtain ⟨-, -, -, hmono, h_loc_9726, h_loc_102, hrec, -⟩ := exists_bihomogeneous_coordinates G blo_104.1
  have height_linear_forms_le : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have homogeneous_component_eq_self_1 : ∀ {b x : ℕ} (j : ℕ), x ≤ b → x ≤ G^[j] b := fun j hx =>
    hx.trans (hmono 0 j _ _ (Nat.zero_le j) le_rfl)
  refine (hrec (g + d) g (fun k => exponential_growth_recurrence G g k + d) (homogeneous_component_eq_self_1 97 (Nat.le_add_right g d)) ?_ ?_).trans (blo_104.2 _)
  · show g + 3 * (g + 1) * g + d ≤ G^[99] (g + d)
    have hg : g ≤ G^[3] (g + d) := homogeneous_component_eq_self_1 3 (Nat.le_add_right g d)
    have hd : d ≤ G^[3] (g + d) := homogeneous_component_eq_self_1 3 (Nat.le_add_left d g)
    have h1 : 1 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_loc_102 (g + d))
    have h3 : 3 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_loc_102 (g + d))
    have hg1 : g + 1 ≤ G^[4] (g + d) := (h_loc_9726 3 _ _ _ hg h1).1
    have hm : 3 * (g + 1) ≤ G^[5] (g + d) := (h_loc_9726 4 _ _ _ (height_linear_forms_le h3 (by norm_num)) hg1).2.1
    have hm' : 3 * (g + 1) * g ≤ G^[6] (g + d) := (h_loc_9726 5 _ _ _ hm (height_linear_forms_le hg (by norm_num))).2.1
    have hs : g + 3 * (g + 1) * g ≤ G^[7] (g + d) := (h_loc_9726 6 _ _ _ (height_linear_forms_le hg (by norm_num)) hm').1
    exact height_linear_forms_le (h_loc_9726 7 _ _ _ hs (height_linear_forms_le hd (by norm_num))).1 (by norm_num)
  · intro j _
    show 2 ^ G (exponential_growth_recurrence G g j) * G (exponential_growth_recurrence G g j) + d ≤ G^[99] (exponential_growth_recurrence G g j + d)
    have hs : exponential_growth_recurrence G g j ≤ G^[0] (exponential_growth_recurrence G g j + d) := Nat.le_add_right _ d
    have continuous_matrix_eq := (h_loc_9726 0 _ _ _ hs hs).2.2.2.2.2
    have differential_eq := (h_loc_9726 1 _ _ _ continuous_matrix_eq continuous_matrix_eq).2.2.2.1
    have hp := (h_loc_9726 2 _ _ _ differential_eq (height_linear_forms_le continuous_matrix_eq (by norm_num))).2.1
    have hd : d ≤ G^[3] (exponential_growth_recurrence G g j + d) := homogeneous_component_eq_self_1 3 (Nat.le_add_left d _)
    exact height_linear_forms_le (h_loc_9726 3 _ _ _ hp hd).1 (by norm_num)

theorem degree_bound_le_of_le (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (blo_104 : theta_locus_at 1 G G') {g k : ℕ} (hk : k ≤ g) (d : ℕ) :
    G (exponential_growth_recurrence G g k + d) ≤ G' (g + d) := by
  obtain ⟨hlt, -, -, hmono, h_loc_9726, -⟩ := exists_bihomogeneous_coordinates G blo_104.1
  have hs : exponential_growth_recurrence G g k + d ≤ G^[0] (exponential_growth_recurrence G g g + d) := Nat.add_le_add_right (iterated_degree_bound_monotone hlt g hk) d
  exact ((h_loc_9726 0 _ _ _ hs hs).2.2.2.2.2.trans (hmono 1 99 _ _ (by norm_num) le_rfl)).trans
    (iterate_degree_bound_le exists_bihomogeneous_coordinates blo_104 g d)

theorem iterated_degree_estimate (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (blo_104 : theta_locus_at 1 G G') {g k m : ℕ} (hk : k ≤ g)
    (hm : m ≤ exponential_growth_recurrence G g k) :
    G (exponential_growth_recurrence G g k) * (2 ^ (G (exponential_growth_recurrence G g k) + 1) + 1) ^ (G (exponential_growth_recurrence G g k) + 1) ^ m ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_loc_9726, h_loc_102, -⟩ := exists_bihomogeneous_coordinates G blo_104.1
  have height_linear_forms_le : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have hy : exponential_growth_recurrence G g k ≤ exponential_growth_recurrence G g g := iterated_degree_bound_monotone hlt g hk
  have he : G (exponential_growth_recurrence G g k) ≤ G^[1] (exponential_growth_recurrence G g g) := blo_104.1.1 hy
  have h1 : 1 ≤ G^[3] (exponential_growth_recurrence G g g) := le_trans (by norm_num) (h_loc_102 _)
  have he1 := (h_loc_9726 3 _ _ _ (height_linear_forms_le he (by norm_num)) h1).1
  have h2 := (h_loc_9726 4 _ _ _ he1 he1).2.2.2.1
  have h21 := (h_loc_9726 5 _ _ _ h2 (height_linear_forms_le h1 (by norm_num))).1
  have hm' : m ≤ G^[6] (exponential_growth_recurrence G g g) := (hm.trans hy).trans (hmono 0 6 _ _ (by norm_num) le_rfl)
  have ten_101 := (h_loc_9726 6 _ _ _ (height_linear_forms_le he1 (by norm_num)) hm').2.2.1
  have hpow2 := (h_loc_9726 7 _ _ _ (height_linear_forms_le h21 (by norm_num)) ten_101).2.2.1
  have szp_100 := (h_loc_9726 8 _ _ _ (height_linear_forms_le he (by norm_num)) hpow2).2.1
  exact (szp_100.trans (hmono 9 99 _ _ (by norm_num) le_rfl)).trans (iterate_degree_bound_le exists_bihomogeneous_coordinates blo_104 g 0)

end Bounds

theorem homogeneous_tangent_relation {G : ℕ → ℕ} (hnext : bounded_variable_elimination) (hG : ∀ b, b < G b) {g : ℕ} {Z K : Type} [Fintype Z]
    [DecidableEq Z] [Field K] [CharZero K] (z : Z → K) (int_109 : Fintype.card Z ≤ g) :
    ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, Bounded_1 (exponential_growth_recurrence G g k) (H j)) ∧ polynomial_coordinate_family_condition U H z ∧
      ¬ Exceptional_1 (G (exponential_growth_recurrence G g k)) fun j : U => z j := by
  have key : ∀ m k (U : Finset Z) (H : Z → MvPolynomial Z ℤ), U.card ≤ m → k + U.card ≤ g →
      (∀ j, Bounded_1 (exponential_growth_recurrence G g k) (H j)) → polynomial_coordinate_family_condition U H z →
      ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, Bounded_1 (exponential_growth_recurrence G g k) (H j)) ∧
        polynomial_coordinate_family_condition U H z ∧ ¬ Exceptional_1 (G (exponential_growth_recurrence G g k)) fun j : U => z j := by
    intro m
    induction m with
    | zero =>
      intro k U H hU hk hH hE
      refine ⟨k, by omega, U, H, hH, hE, fun hx => ?_⟩
      obtain ⟨j, hj, -⟩ := hnext _ Z K U H z (fun j => effective_form_bound_mono (hH j) (hG _).le) hE hx
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    | succ m ih =>
      intro k U H hU hk hH hE
      by_cases hx : Exceptional_1 (G (exponential_growth_recurrence G g k)) fun j : U => z j
      · obtain ⟨j, hj, H', h_le_7456, hle_121⟩ := hnext _ Z K U H z (fun j => effective_form_bound_mono (hH j) (hG _).le) hE hx
        have hcard := Finset.card_erase_of_mem hj
        have := Finset.card_pos.2 ⟨j, hj⟩
        exact ih (k + 1) (U.erase j) H' (by omega) (by omega) h_le_7456 hle_121
      · exact ⟨k, by omega, U, H, hH, hE, hx⟩
  exact key _ 0 Finset.univ 0 le_rfl (by simpa using int_109) (fun _ => ⟨by simp, by simp⟩) (zero_family_coordinate_condition z)

theorem theta_locus_substitution_bound (exists_bihomogeneous_coordinates : iterate_and_jump_growth_laws) (hnext : bounded_variable_elimination) (hgen : point_set_condition_of_not_exceptional) (ten_101 : coordinate_minor_product_identity)
    {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g : ℕ) {Z σ ν : Type} [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (hcard : Fintype.card (Z ⊕ σ ⊕ ν) ≤ g)
    (hρ : ∀ i, Bounded_1 g (ρ i)) {F : Type} [Field F] [NumberField F] (K : ℕ → ℝ) (err : ℝ)
    (hK : ∀ k ≤ g, K (exponential_growth_recurrence G g k) ≤ 3 * (g + 1) * err)
    (hF : ∀ (n : ℕ) (σ' ν' : Type) [Fintype σ'] [DecidableEq σ'] [Fintype ν'] [DecidableEq ν']
      (ρ' : ν' → MvPolynomial (σ' ⊕ ν') ℤ), g ≤ n → Fintype.card (σ' ⊕ ν') ≤ n → (∀ i, Bounded_1 n (ρ' i)) →
      ∀ (x : σ' ⊕ ν' → F) (v : σ' → σ' ⊕ ν' → F), Tangent_1 ρ' x v → Exceptional_1 (G n) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ' → σ' ⊕ ν') (b : FinitePlace F → σ' → σ' ⊕ ν'),
          (∀ w, coordinate_minor x v (a w) ≠ 0) → (∀ w, coordinate_minor x v (b w) ≠ 0) →
          adelic_height (coordinate_minor x v) (fun I s => x (I s)) a b ≤ (1 / (n + 1) : ℝ) * ∑ l, logHeight₁ (x l) + K n)
    (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) (hT : ∀ p ∈ T, polynomial_direction_condition_2 ρ z p.1 p.2)
    (hD : point_set_condition (G' g) T) :
    ∃ p ∈ T, projective_integrality_at z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) + err) := by
  classical
  have hlt := (exists_bihomogeneous_coordinates G blo_104.1).1
  have hc := hcard
  simp only [Fintype.card_sum] at hc
  have int_109 : Fintype.card Z ≤ g := by omega
  obtain ⟨k, hk, U, H, hH, hE, h_loc_7625⟩ := homogeneous_tangent_relation (G := G) hnext hlt z int_109
  have form_nonneg_of_mem : g + 3 * (g + 1) * g ≤ exponential_growth_recurrence G g k := iterated_degree_bound_monotone hlt g (Nat.zero_le k)
  have hgn : g ≤ exponential_growth_recurrence G g k := le_trans (Nat.le_add_right _ _) form_nonneg_of_mem
  have h_loc_11508 : ∀ j ∈ U, z j ≠ 0 := fun j hj =>
    coordinate_ne_zero_of_not_exceptional (lt_of_le_of_lt (Nat.zero_le _) (hlt _)) h_loc_7625 ⟨j, hj⟩
  have h_le_1128 : Fintype.card U ≤ Fintype.card Z := by simpa using Finset.card_le_univ U
  have hUc : Fintype.card U + Fintype.card {j // j ∉ U} = Fintype.card Z := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hσ : 3 * (g + 1) * Fintype.card σ ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  have h_le_2748 : 3 * (g + 1) * (Fintype.card σ + Fintype.card ν) ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p, hpT, h_arg_13604⟩ := hgen (G (exponential_growth_recurrence G g k)) (3 * (g + 1)) U σ ν F (fun j : U => z j) T h_loc_7625
    (point_set_condition_mono hD (iterated_degree_estimate exists_bihomogeneous_coordinates blo_104 hk (by omega)))
  obtain ⟨R, V, hR, h_loc_17045, h_exists_166⟩ := ten_101 (exponential_growth_recurrence G g k) (3 * (g + 1)) Z σ ν F ρ U H z (fun i => (p i).1)
    (fun i => (p i).2) (fun i => effective_form_bound_mono (hρ i) hgn) hH hE (fun i => hT _ (hpT i))
  have h_le_5228 : Fintype.card ((U ⊕ Fin (3 * (g + 1)) × σ) ⊕ {j // j ∉ U} ⊕ Fin (3 * (g + 1)) × ν) ≤
      exponential_growth_recurrence G g k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_add] at h_le_2748
    omega
  rcases hF (exponential_growth_recurrence G g k) _ _ R hgn h_le_5228 hR _ V h_loc_17045 with hex | hbound
  · exact absurd hex h_arg_13604
  refine (infinite_place_assignment_bound (by omega : 0 < 3 * (g + 1)) z (fun i => (p i).1) (fun i => (p i).2)
    (fun i => (1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) + err) ?_).elim
    fun i hi => ⟨p i, hpT i, hi⟩
  intro a b ha hb
  have h1 := coordinate_minor_product_bound h_loc_11508 ?hX₁ ?hX₂ h_exists_166 a b ha hb
  case hX₁ => exact fun _ _ => rfl
  case hX₂ => exact fun I q => by rcases h : I q.1 q.2 with s | m <;> simp [h]
  have h2 := hbound _ _ (fun w => coordinate_minor_ne_zero_of_factors h_loc_11508 h_exists_166 fun i => ha i w)
    (fun w => coordinate_minor_ne_zero_of_factors h_loc_11508 h_exists_166 fun i => hb i w)
  have h3 : ∑ l, logHeight₁ (Sum.elim (Sum.elim (fun j : U => z j) fun q : Fin (3 * (g + 1)) × σ =>
      (p q.1).1 (.inl q.2)) (Sum.elim (fun j : {j // j ∉ U} => z j) fun q : Fin (3 * (g + 1)) × ν =>
        (p q.1).1 (.inr q.2)) l) = ∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have hsplit : ∑ j : U, logHeight₁ (z j) + ∑ j : {j // j ∉ U}, logHeight₁ (z j) = ∑ j, logHeight₁ (z j) := by
      convert Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ U) fun j => logHeight₁ (z j)
    linarith
  rw [h3] at h2
  have hK' := hK k hk
  have hA : 0 ≤ ∑ j, logHeight₁ (z j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hB : 0 ≤ ∑ i, ∑ l, logHeight₁ ((p i).1 l) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have hng : (g : ℝ) + 1 ≤ exponential_growth_recurrence G g k + 1 := by exact_mod_cast Nat.add_le_add_right hgn 1
  have tangent_size_one_of_height_axioms : 1 / ((exponential_growth_recurrence G g k : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := one_div_le_one_div_of_le hg0 hng
  have rat_norm_inv_two_le_one : 1 / ((exponential_growth_recurrence G g k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (exponential_growth_recurrence G g k) : (0 : ℝ) ≤ _)]
  have h4 : 1 / ((exponential_growth_recurrence G g k : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l)) ≤
      ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_right tangent_size_one_of_height_axioms hB, mul_le_mul_of_nonneg_right rat_norm_inv_two_le_one hA]
  have hsum : ∑ i : Fin (3 * (g + 1)), (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) +
      err) = 3 * ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) +
        3 * (g + 1) * err := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsum]
  linarith

end number_field_polynomial_system

open number_field_polynomial_system in
theorem number_field_polynomial_system_holds : number_field_polynomial_system := by
  intro exists_bihomogeneous_coordinates hnext hgen ten_101 G G' blo_104
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ Real.log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  refine ⟨fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ _ z T hT hD => ?_,
    fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ hd z T hT hD => ?_⟩
  · refine theta_locus_substitution_bound exists_bihomogeneous_coordinates hnext hgen ten_101 blo_104 g ρ hcard hρ
      (fun n => (G (n + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) _ (fun k hk => ?_)
      (fun n σ' ν' _ _ _ _ ρ' _ hc hb x v ht => hF n σ' ν' ρ' hc hb F x v ht) z T hT hD
    have h1 : (G (exponential_growth_recurrence G g k + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast degree_bound_le_of_le exists_bihomogeneous_coordinates blo_104 hk (finrank ℚ F)
    have hl := hL F
    have h0 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    show (G (exponential_growth_recurrence G g k + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      3 * (g + 1) * ((G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h3 : (0 : ℝ) ≤ (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    have hg : (1 : ℝ) ≤ 3 * (g + 1) := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    nlinarith
  · refine theta_locus_substitution_bound exists_bihomogeneous_coordinates hnext hgen ten_101 blo_104 g ρ hcard hρ (fun n => Real.log |(discr F : ℝ)| + G n) _
      (fun k hk => ?_) (fun n σ' ν' _ _ _ _ ρ' hgn hc hb x v ht =>
        (hF n σ' ν' ρ' hc hb F (hd.trans hgn) x v ht).imp_right fun h a b ha hb =>
          (h a b ha hb).trans_eq (by ring)) z T hT hD
    have h1 : (G (exponential_growth_recurrence G g k) : ℝ) ≤ G' g := by
      exact_mod_cast degree_bound_le_of_le exists_bihomogeneous_coordinates blo_104 hk 0
    have hl := hL F
    have hg : (0 : ℝ) < g + 1 := by positivity
    show Real.log |(discr F : ℝ)| + G (exponential_growth_recurrence G g k) ≤
      3 * (g + 1) * (Real.log |(discr F : ℝ)| / (g + 1) + G' g)
    have h3 : 3 * ((g : ℝ) + 1) * (Real.log |(discr F : ℝ)| / (g + 1)) = 3 * Real.log |(discr F : ℝ)| := by
      field_simp
    have h4 : (G' g : ℝ) ≤ 3 * (g + 1) * G' g := by
      nlinarith [(Nat.cast_nonneg (G' g) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    rw [mul_add, h3]
    linarith

end Corollaries_1.DifferentialMatrixModel
