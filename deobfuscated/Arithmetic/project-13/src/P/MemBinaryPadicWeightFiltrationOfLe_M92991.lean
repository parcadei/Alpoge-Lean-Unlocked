import P.IndependentTriple_M69566
import P.RationalShadowEstimate_M52590
import P.UpInjective_M21827
import P.ExistsUniformTraceBound_M44118
import P.PadicInvNormLeOfDvd_M01568
import P.ExistsFieldModelOfSaturation_M93537
import P.IdealNormConditionHolds_M91635

section

noncomputable section
namespace w_arith.V.is_adapted_family
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

namespace ArithmeticPolynomials_4
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_binary_padic_weight_filtration_of_le {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AnalyticCoordinateData K n ι} (h : A ∈ weight_filtration_1 p _ K ω x)
    (hxy : x ≤ y) :
    A ∈ weight_filtration_1 p _ K ω y := mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hxy

theorem fin_prod_mem_weight_filtration_mul {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → AnalyticCoordinateData K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weight_filtration_1 p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weight_filtration_1 p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weight_filtration_add_2 (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem fin_prod_mem_weight_filtration {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → AnalyticCoordinateData K n ι)
    (h : ∀ j, A j ∈ weight_filtration_1 p _ K ω γ) : ∏ j, A j ∈ weight_filtration_1 p _ K ω (a * γ) := by
  have := fin_prod_mem_weight_filtration_mul Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mul_mem_mul_weight_filtration {ι : Type} {M : Submodule K (AnalyticCoordinateData K n ι)} {c c' : ℝ} {x y : AnalyticCoordinateData K n ι}
    (hx : x ∈ M * weight_filtration_1 p _ K 1 c) (hy : y ∈ weight_filtration_1 p _ K 1 c') : x * y ∈ M * weight_filtration_1 p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_weight_filtration_add_2 hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem filtration_product_le {ι κ : Type} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k)
    (hc : c ≤ c') :
    associated_submodule_2 p K n b r * weight_filtration_1 p _ K 1 c ≤ associated_submodule_2 p K n k r * weight_filtration_1 p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
      mem_binary_padic_weight_filtration_of_le h (by exact_mod_cast hb)))
    fun _ h => mem_binary_padic_weight_filtration_of_le h hc

def exists_torsion_scalar_translate {ι : Type} (l : ι) (j : ℕ) (h : j < n) : RelationTerm fun _ : ι => n := ⟨(l, j), h⟩

def integral_model_variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : AnalyticCoordinateData K n ι :=
  (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def witt_component_hom_1 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem witt_component_eq_coeff_pow {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    witt_component_hom_1 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem generator_mem_weight_filtration_2 {ι : Type} (hn : 0 < n) (l : ι) : integral_model_variable p K n l ∈ weight_filtration_1 p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (exists_universal_support_polynomial p (fun _ : ι => n) K l).coeff 0 = (X (exists_torsion_scalar_translate l 0 hn) : AnalyticCoordinateData K n ι) := dif_pos hn
  rw [integral_model_variable, hu, X_pow_eq_monomial]
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply,
      Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [exists_monic_division_degree_bound, exists_torsion_scalar_translate, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem universal_coeff_inl_1 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j) =
      (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = X (exists_torsion_scalar_translate a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (exists_universal_support_polynomial p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem flag_relation_of_common_factor {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → AnalyticCoordinateData K n (α ⊕ β)) (g : AnalyticCoordinateData K n (α ⊕ β))
    (h : ∀ j, flag_vanishing_condition p K n den num (P j - g * R j)) :
    flag_vanishing_condition p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
      Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem flag_vanishing_difference_pow {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : AnalyticCoordinateData K n (α ⊕ β)} (a : ℕ) (h : flag_vanishing_condition p K n den num (Y - Z)) :
    flag_vanishing_condition p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem left_coordinate_apply {α β : Type} (u : α) :
    left_coordinate_data p K n (β := β) u = pull p K n Sum.inl (integral_model_variable p K n u) := by
  rw [integral_model_variable, map_pow, universal_coeff_inl_1]
  rfl

theorem sum_coordinate_data_of_denominator {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    sum_coordinate_data p K n (β := β) den =
      pull p K n Sum.inl ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, sum_coordinate_data]
  congr 1
  have is_unit_of_matrix_base_change : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : α => n) K)) = witt_vector_mv_polynomial_eval p K fun a =>
          exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [witt_vector_mv_polynomial_eval, comp_eval₂Hom, witt_vector_mv_polynomial_eval]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact universal_coeff_inl_1 a j
  rw [← is_unit_of_matrix_base_change, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem sum_coordinate_of_degree_le {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : sum_coordinate_data p K n (β := β) den ∈ weight_filtration_1 p
    (fun _ : α ⊕ β => n) K 1 N := by
  have key : sum_coordinate_data p K n (β := β) den =
      ((witt_component_hom_1 p n (AnalyticCoordinateData K n (α ⊕ β))).comp
          (witt_vector_mv_polynomial_eval p K fun a => exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, witt_vector_mv_polynomial_eval, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((witt_component_hom_1 p n (AnalyticCoordinateData K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (AnalyticCoordinateData K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (AnalyticCoordinateData K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, witt_component_eq_coeff_pow, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_binary_padic_weight_filtration_of_le (fin_prod_mem_weight_filtration_mul _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_weight_filtration_4 (generator_mem_weight_filtration_2 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end ArithmeticPolynomials_4

end w_arith.V.is_adapted_family

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.V.is_adapted_family.WittBaseChange
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound

section prime_measure_data_1
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def coordinate_relation_term_2 (m : ℕ) (l : ι) : RelationTerm fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem universal_witt_coeff_zero (m : ℕ) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 = X (coordinate_relation_term_2 m l) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  rfl

theorem lift_variable_eq_prime_power (m : ℕ) (l : ι) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) = X (coordinate_relation_term_2 m l) ^ p ^ m := by
  rw [disjoint_average_norm_dist_bounds, aeval_X, universal_witt_coeff_zero, Nat.add_sub_cancel]

theorem prime_pow_mul_coordinate_weight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * exists_monic_division_degree_bound p (coordinate_relation_term_2 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound, coordinate_relation_term_2, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem constant_power_mem_submodule (m : ℕ) {κ : Type} (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => m + 1))
    (k : ℕ) (i : κ)
    (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ associated_submodule_2 p K (m + 1) k r := by
  have hd : finrank_adjoin_le_card_of_galois_labels p (1 : κ → ℝ)
      (Finsupp.single (coordinate_relation_term_2 m i) (p ^ m)) = 1 := by
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
    exact prime_pow_mul_coordinate_weight m 1 i
  have hs : ∀ a ∈ (X (coordinate_relation_term_2 m i) ^ p ^ m :
      Pol_101 K fun _ : κ => m + 1).support, a = Finsupp.single (coordinate_relation_term_2 m i) (p ^ m) := by
    intro a ha
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (coordinate_relation_term_2 m i) ^ p ^ m,
      Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 fun a ha => ?_, mem_iff_support_weight_le.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (coordinate_relation_term_2 m i) ^ p ^ m) = (r i).coeff 0 ^ p ^ m
    rw [map_pow, ev, aeval_X]
    try rfl

theorem mem_weight_filtration_of_total_degree (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K F ∈ weight_filtration_1 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := MultivariatePolynomialCoefficients.exists_support_preimage_of_power_substitution
    (f := fun l => coordinate_relation_term_2 m l) (e := fun _ => p ^ m)
    (fun l => lift_variable_eq_prime_power m l) hb
  have hw : finrank_adjoin_le_card_of_galois_labels p τ (MultivariatePolynomialCoefficients.up (fun l => coordinate_relation_term_2 m l)
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    MultivariatePolynomialCoefficients.weight_up_eq (fun l => prime_pow_mul_coordinate_weight m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end prime_measure_data_1

section frobenius
variable {p : ℕ} [Fact p.Prime]

def witt_ghost_component_1 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem ghost_component_eq_coeff_zero_pow (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    witt_ghost_component_1 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem witt_eval_rename {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    witt_ghost_component_1 (Pol_101 K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) P) =
      disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (rename y (map (witt_ghost_component_1 K m) P)) := by
  have h : (witt_ghost_component_1 (Pol_101 K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y l)) =
      (disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K).toRingHom.comp
          ((rename y).toRingHom.comp (map (witt_ghost_component_1 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, ghost_component_eq_coeff_zero_pow,
          WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, disjoint_average_norm_dist_bounds, aeval_C,
            MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', ghost_component_eq_coeff_zero_pow, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, disjoint_average_norm_dist_bounds, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem sum_coordinate_succ {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    sum_coordinate_data p K (m + 1) (β := β) den = disjoint_average_norm_dist_bounds p _ K (rename Sum.inl (map (witt_ghost_component_1 K m) den)) := by
  rw [← witt_eval_rename m Sum.inl den, ghost_component_eq_coeff_zero_pow, sum_coordinate_data, witt_vector_mv_polynomial_eval, MvPolynomial.algebraMap_eq,
      Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem left_coordinate_inclusion {α β : Type} (n : ℕ) (a : α) : left_coordinate_data p K n (β := β) a =
    disjoint_average_norm_dist_bounds p _ K (X (.inl a)) := by
  rw [left_coordinate_data, disjoint_average_norm_dist_bounds, aeval_X]

theorem witt_relation_mem_submodule {ι κ γ : Type} (m k : ℕ) (hk : 1 ≤ k)
    (Rel : κ → MvPolynomial γ (WittVector p K))
    (y : κ → γ → ι) (q : κ) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (rename (y q) (map (witt_ghost_component_1 K m) (Rel q))) ∈
      associated_submodule_2 p K (m + 1) k
        (fun q => eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => m + 1) K (y q l))
            (Rel q)) := by
  rw [← witt_eval_rename, ghost_component_eq_coeff_zero_pow]
  exact constant_power_mem_submodule m _ k q hk

theorem bivariate_total_degree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem lifted_variable_mem_weight_filtration_one {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    disjoint_average_norm_dist_bounds p (fun _ : ι => m + 1) K (X l) ∈ weight_filtration_1 p _ K τ (τ l) := by
  have h := mem_weight_filtration_of_total_degree (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius

section pull
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem pull_constant {σ ι : Type} (n : ℕ) (e : σ → ι) (c : K) : pull p K n e (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (pull p K n e).commutes c

theorem map_support_polynomial {σ ι : Type} (n : ℕ) (e : σ → ι) (l : σ) :
    WittVector.map (pull p K n e).toRingHom (exists_universal_support_polynomial p (fun _ : σ => n) K l) =
        exists_universal_support_polynomial p (fun _ : ι => n) K (e l) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · have hX : (exists_universal_support_polynomial p (fun _ : σ => n) K l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h, ↓reduceDIte]
    rw [hX, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, pull]
    exact ev_variable _ _
  · simp only [exists_universal_support_polynomial, WittVector.coeff_mk, h, ↓reduceDIte, map_zero]

theorem witt_eval_substitution {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (pull p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => exists_universal_support_polynomial p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, pull_constant]
  · funext l
    exact map_support_polynomial n e (y l)
end pull

section complex_base_fiber_tuple_term
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem pow_sub_pow_mem_weight_filtration {M : Submodule K (Pol_101 K dep)} {x y : Pol_101 K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weight_filtration_1 p dep K 1 c)
    (hy : y ∈ weight_filtration_1 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
        x ^ E - y ^ E ∈ M * weight_filtration_1 p dep K 1 (2 * E * c) := by
  rw [← (Commute.all x y).geom_sum₂_mul E, mul_comm (∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i))]
  refine Submodule.mul_mem_mul hxy (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : i ≤ E := (Finset.mem_range.1 hi).le
  refine constant_depth_weight_filtration_mono_1 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx i) (pow_mem_weight_filtration_4 hy (E - 1 - i)))
  have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
  have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
  linarith

end complex_base_fiber_tuple_term

end w_arith.V.is_adapted_family.WittBaseChange

end

end

noncomputable section
namespace w_arith.V.is_adapted_family
open NumberField Module w_arith.translated_modular_norm w_arith.F AbcStatement_1

theorem ht_coe_le {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ lie_hom_of_commutator x := by
  have h := ideal_norm_condition_holds_1 F x 1 one_ne_zero
  have hlo_136 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : log_residue_norm (1 : 𝓞 F) = 0 := by simp [log_residue_norm]
  rw [hlo_136, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * lie_hom_of_commutator x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold lie_hom_of_commutator
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (infinite_place_le_house_1 w _))
  rw [← Finset.sum_mul, sum_place_mult_eq_finrank] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * lie_hom_of_commutator x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem log_norm_eq_log_residue_norm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    derivation_finset_prod (Algebra.norm ℤ x) = log_residue_norm x := by
  unfold derivation_finset_prod log_residue_norm
  rw [max_eq_right (NumberFieldIntegers_1.one_le_abs_norm x hx)]

theorem number_field_polynomial_bound_holds_6 : integer_log_size_infinite_place_laws := by
  intro F _ _
  refine ⟨one_le_number_field_log_bound, fun x y => ?_⟩
  obtain ⟨hmul, log_height_add_le_of_finrank_le, hneg, hnn, height_ratio_le, hnorm, -, hint⟩ := integral_extension_condition_holds_2 F x y
  refine ⟨hmul, log_height_add_le_of_finrank_le, hneg, hnn, height_ratio_le, ht_coe_le x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * lie_hom_of_commutator (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [derivation_finset_prod] using this
    · rw [log_norm_eq_log_residue_norm x hx]
      exact (hnorm hx).2
  · intro hx
    rw [log_norm_eq_log_residue_norm x hx, sum_log_eq_log_residue_norm x hx]
  · intro L hL
    refine ⟨fun h w => ?_, height_le_of_infinite_place_bound_2 hL⟩
    have h1 : w (x : F) ≤ Real.exp (lie_hom_of_commutator x) := by
      unfold lie_hom_of_commutator
      rw [Real.exp_log (by positivity)]
      exact (infinite_place_le_house_1 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

end w_arith.V.is_adapted_family

end
