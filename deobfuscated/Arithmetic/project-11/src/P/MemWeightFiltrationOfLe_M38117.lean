import P.PolynomialHeightCondition_M54303
import P.ShiftedEntryEqDiagonalEntry_M23768
import P.MemWeightFiltrationMono_M38499
import P.PrimeRingCriterion_M76977
import P.TruncateEqIffCoeffEq_M14500

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

variable {p : ℕ} [Fact p.Prime]
section projective_valuation_criterion
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weighted_degree_eq_sum (ω : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * exists_monic_division_degree_bound p v) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem one_mem_weight_filtration_zero_2 (ω : ι → ℝ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

theorem mem_weight_filtration_of_le_7 {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : Pol_101 K dep}
    (hQ : Q ∈ weight_filtration_1 p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans hγ

theorem prod_pow_mem_weight_filtration (ω : ι → ℝ) {σ : Type} (s : Finset σ) (f : σ → Pol_101 K dep) (e : σ → ℕ)
    (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weight_filtration_1 p dep K ω (β v)) : ∏ v ∈ s,
        f v ^ e v ∈ weight_filtration_1 p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_filtration_zero_2 (p := p) (K := K) (dep := dep) ω
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem weight_filtration_reindex {ι' : Type} {h_loc_2562 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ)
    (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ weight_filtration_1 p h_loc_2562 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ∈ weight_filtration_1 p dep K W γ) : ev K dep z Q ∈ weight_filtration_1 p h_loc_2562 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_filtration_of_le_7 ?_ (prod_pow_mem_weight_filtration ω a.support _ a
    (fun v => W v.1.1 * exists_monic_division_degree_bound p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← weighted_degree_eq_sum]
  exact mem_iff_support_weight_le.1 hQ a ha

theorem witt_coeff_mem_weight_filtration {ι' : Type} {h_loc_2562 : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι)
    (z : WittCoordinateLift p ι (Pol_101 K h_loc_2562))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ weight_filtration_1 p h_loc_2562 K ω
        (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : Pol_101 K dep} {γ : ℝ} (hQ : Q ∈ weight_filtration_1 p dep K W γ)
    (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    ev K dep z Q ∈ weight_filtration_1 p h_loc_2562 K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_filtration_of_le_7 ?_ (prod_pow_mem_weight_filtration ω a.support _ a
    (fun v => W v.1.1 * exists_monic_division_degree_bound p v) fun v wed_100 => hz v.1.1 (hS a ha v wed_100) v.1.2 v.2))
  rw [← weighted_degree_eq_sum]
  exact mem_iff_support_weight_le.1 hQ a ha

theorem constant_weight_scaling (ω : ι → ℝ) (W : ℝ) (a : Mat_100 dep) (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    finrank_adjoin_le_card_of_galois_labels p ω a = W * finrank_adjoin_le_card_of_galois_labels p 1 a := by
  rw [weighted_degree_eq_sum, weighted_degree_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v wed_100 => by rw [h v wed_100, Pi.one_apply]; ring

theorem mem_weight_filtration_of_le_3 {ω : ι → ℝ} {γ : ℝ} {Q : Pol_101 K dep} (hQ : Q ∈ weighted_polynomial_subspace p dep K ω γ) :
    Q ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).le

end projective_valuation_criterion

section deg_101
variable (N q d t u : ℕ)

theorem derivation_defects_mul_packing_degree : lie_derivation_defects N q d t * packing_degree_bound_1 N q d t = d * ((packing_count N q t + 1) * polynomial_family_index_bound N q d t + packing_degree_bound_1 N q d t) := by
  unfold lie_derivation_defects polynomial_family_index_bound; ring

theorem one_le_derivation_defects {d : ℕ} (hd : 1 ≤ d) : 1 ≤ lie_derivation_defects N q d t := by
  unfold lie_derivation_defects
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1 ((packing_count N q t + 1) * N * (kappa9_1 N q t + kappa8_1 N q)))

theorem packing_degree_lower_bound : 4 + 4 * d * N ≤ packing_degree_bound_1 N q d t := by
  have hs : 1 ≤ kappa9_1 N q t + kappa8_1 N q := by unfold kappa8_1; omega
  have hN : N ≤ N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (kappa9_1 N q t + kappa8_1 N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold packing_degree_bound_1 kappa11_1
  nlinarith [Nat.zero_le ((4 * packing_count N q t + 4) * (packing_count N q t + 1) * (lie_representation_prod N q t + 1))]

theorem witt_degree_lower_bound : packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) + polynomial_family_index_bound N q d t + 1 ≤ witt_degree_bound N q d t := by
  unfold witt_degree_bound
  set S := packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) + polynomial_family_index_bound N q d t + pairing_count N q t + packing_scale N q t + 4
  calc packing_degree_bound_1 N q d t * (lie_derivation_defects N q d t + 1) + polynomial_family_index_bound N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem polynomial_index_le_pairing : (packing_count N q t + 1) * polynomial_family_index_bound N q d t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  have key : ∀ S : ℕ, packing_count N q t + 1 ≤ S → polynomial_family_index_bound N q d t ≤ S → (packing_count N q t + 1) * polynomial_family_index_bound N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (packing_count N q t + 1) * polynomial_family_index_bound N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold self_pairing_eq_one_of_not_isomorphic
  exact key _ (by omega) (by omega)

theorem one_le_pairing_bound : 1 ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
  unfold self_pairing_eq_one_of_not_isomorphic
  exact Nat.one_le_pow _ _ (by omega)

theorem packing_degree_estimate_1 {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    recursive_packing_degree_estimate N q d t u h' 0 / d = (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + kappa11_1 N q d t + 1) * packing_degree_bound_1 N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [recursive_packing_degree_estimate]
  field_simp
end deg_101

section h_arg_9424
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem submodule_mul_mono_right {M M' M'' : Submodule K (Pol_101 K dep)} (h : M' ≤ M'') : M * M' ≤
    M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem mul_mem_filtered_module {M : Submodule K (Pol_101 K dep)} {x y : ℝ} {F G : Pol_101 K dep}
    (hF : F ∈ M * weight_filtration_1 p dep K 1 x)
    (hG : G ∈ weight_filtration_1 p dep K 1 y) : G * F ∈ M * weight_filtration_1 p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (mul_mem_weight_filtration_add_2 hr hG)
  · rw [mul_add]; exact add_mem ha hb

theorem mem_mul_weight_filtration_mono {M : Submodule K (Pol_101 K dep)} {x y : ℝ} (hxy : x ≤ y) {F : Pol_101 K dep}
    (hF : F ∈ M * weight_filtration_1 p dep K 1 x) : F ∈ M * weight_filtration_1 p dep K 1 y :=
  submodule_mul_mono_right (fun _ h => mem_weight_filtration_of_le_7 hxy h) hF

theorem pow_sub_pow_mul_mem {M : Submodule K (Pol_101 K dep)} {x y F : Pol_101 K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weight_filtration_1 p dep K 1 c) (hy : y ∈ weight_filtration_1 p dep K 1 c) (hF : F ∈ weight_filtration_1 p dep K 1 c')
    (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * weight_filtration_1 p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mul_mem_weight_filtration_add_2 (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine mem_weight_filtration_of_le_7 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx a) (pow_mem_weight_filtration_4 hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) =
        T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith
end h_arg_9424

section objects
variable (p) (N q d t : ℕ)

abbrev weight_filtration_index_type : Type := Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1

abbrev polynomial_index_7 : Type := Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : polynomial_block_index_type N q d × Fin d => packing_count N q t + 1

def coordinate_term (l : auxiliary_variable_index_1 N q d × Fin d) : RelationTerm fun _ : auxiliary_variable_index_1 N q d × Fin d => packing_count N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def augmented_witt_lift_1 (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin (N + 1)) (weight_filtration_index_type p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (weight_filtration_index_type p N q d t))
    (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.f670928 ρ, i)) fun k =>
      ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* weight_filtration_index_type p N q d t) (a b) *
        exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.n ρ k b, i)

def witt_coordinate_lift_of_vector (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    WittCoordinateLift p (Fin (N + 1)) (polynomial_index_7 p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (polynomial_index_7 p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* polynomial_index_7 p N q d t) (-a b) *
      exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) ((.inl (ρ, k, b) : polynomial_block_index_type N q d), i)

variable {R : Type} [CommRing R]

def matrix_atlas_transform (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (i : Fin d) (f : Fin q) (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin (N + 1) => packing_count N q t + 1 :=
  ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (polynomial_atlas_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N)
    (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
      (matrix_witt_coordinates p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N (map_matrix_witt p N q d σ B i f)) P)

def witt_matrix_coordinate (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) : WittCoordinateLift p (Fin (N + 1)) (weight_filtration_index_type p N q d t) :=
  WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : polynomial_block_index_type N q d × Fin d => packing_count N q t + 1)
    (matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1))).toRingHom (witt_coordinate_lift_of_vector p N q d t i ρ a)

def witt_matrix_coordinate_1 (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) :
    weight_filtration_index_type p N q d t :=
  ∑ I ∈ (eventually_distance_bound_of_rationality p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (matrix_atlas_transform p N q d t σ B i (h_loc_13883 ρ) P)).support with finrank_adjoin_le_card_of_galois_labels p 1 I < 1,
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (augmented_witt_lift_1 p N q d t i ρ a)
        (D p (PrimeLocalAnalysis.padic_matrix_set_transform p) I (matrix_atlas_transform p N q d t σ B i (h_loc_13883 ρ) P)) *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ a) (monomial I 1)
end objects

section chain

theorem map_witt_vector_transform {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (y : WittVector p S) :
    WittVector.map f (witt_vector_transform p n y) = witt_vector_transform p n (WittVector.map f y) := by
  simp only [witt_vector_transform, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_witt_transform_congr {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n)
    {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (witt_vector_transform p k y) = WittVector.truncate n (witt_vector_transform p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 h) 0 hn
  simp only [witt_vector_transform, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem truncate_witt_transform_mul {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (witt_vector_transform p n y * y) =
        WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => ?_
  rw [mul_comm (witt_vector_transform p n y) y, map_pow]
  exact prime_ring_criterion_1 p S n y j hj

theorem map_universal_witt_polynomial {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    (z : WittCoordinateLift p ι S)
    (l : ι) : WittVector.truncate n (WittVector.map
        (ev K (fun _ : ι => n) z : Pol_101 K (fun _ : ι => n) →+* S)
      (exists_universal_support_polynomial p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) :=
  truncate_eval_universal_witt (dep := fun _ : ι => n) (K := K) z l

theorem map_witt_constant {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittCoordinateLift p ι S)
    (c : WittVector p K) : WittVector.map (ev K dep z : Pol_101 K dep →+* S)
        (WittVector.map (C : K →+* Pol_101 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (ev K dep z).commutes (c.coeff j)

theorem universal_witt_coeff_zero_1 {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K l).coeff 0 =
        X (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : ι => m + 1) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem witt_coordinate_specialization {R : Type} [CommRing R] (N q d t : ℕ)
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (k : Fin N) (b : Fin (N - 1)) :
    matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1) ((.inl (ρ, k, b) : polynomial_block_index_type N q d), i) =
      exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.n ρ k b, i) - exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.f670928 ρ, i) *
        ∑ j, WittVector.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* weight_filtration_index_type p N q d t) (σ i (B (h_loc_13883 ρ) k j)) *
          exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b j, i) := by
  simp only [matrix_entry_witt_lift, auxiliary_matrix_entry_polynomial, auxiliary_matrix_equations, auxiliary_matrix_polynomial, eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C,
      RingHom.comp_apply]

end chain

section h_arg_11654
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem specialized_polynomial_bound (hF : multivariate_polynomial_family_condition) (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (h_loc_13883 : Fin d → Fin q) (M M₀ : ℤ) (sec_103 : ℕ) (j₁ j₂ : Fin N)
    (i ρ : Fin d)
    (dif_105 : (σ i (B (h_loc_13883 ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin N => packing_count N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (z : WittCoordinateLift p (Fin N) S) (x : S),
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) z P) :
    X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ, i)) ^ ((packing_count N q t + 1) * W) *
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => packing_count N q t + 1) (auxiliary_witt_lift p N q d (packing_count N q t + 1) i a) P =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => packing_count N q t + 1)
        (augmented_witt_lift_1 p N q d t i ρ a + witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ a)
        (matrix_atlas_transform p N q d t σ B i (h_loc_13883 ρ) P) := by
  classical
  set z := augmented_witt_lift_1 p N q d t i ρ a + witt_matrix_coordinate p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ i ρ a with hz
  set ε : WittVector p (weight_filtration_index_type p N q d t) := exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.f670928 ρ, i) with hε
  set x := auxiliary_witt_lift p N q d (packing_count N q t + 1) i a with hx
  set pair_indexed_matrix : Matrix (Fin N) (Fin N) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := (B (h_loc_13883 ρ)).map (σ i) with weight_le
  have hdet' : pair_indexed_matrix.det.coeff 0 ≠ 0 := by
    rw [weight_le, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact dif_105
  set w : WittCoordinateLift p (Fin N) (weight_filtration_index_type p N q d t) := fun j => witt_vector_transform p (packing_count N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ, i)) := universal_witt_coeff_zero_1 (packing_count N q t) _
  have h1 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => (packing_count N q t + 1)) w P =
      X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ, i)) ^ ((packing_count N q t + 1) * W) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x P := by
    have e1 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => (packing_count N q t + 1)) w =
        ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun j => WittVector.teichmuller p
            (X (coordinate_term N q d t (auxiliary_variable_index_1.f670928 ρ, i)) ^ (packing_count N q t + 1)) * x j) := by
      refine ev_eq_of_truncate_eq fun j => ?_
      show WittVector.truncate (packing_count N q t + 1) (witt_vector_transform p (packing_count N q t + 1) ε * ε * x j) =
          WittVector.truncate (packing_count N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, truncate_witt_transform_mul, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N pair_indexed_matrix hdet' (weight_filtration_index_type p N q d t) w P
  have h_loc_8439 : z 0 = ε := by
    simp [hz, augmented_witt_lift_1, witt_matrix_coordinate, witt_coordinate_lift_of_vector, WittCoordinateLift.map, hε]
  have integral_linear_independence : ∀ k : Fin N, WittVector.truncate (packing_count N q t + 1) (z k.succ) =
      WittVector.truncate (packing_count N q t + 1)
      (∑ b, WittVector.map (C : (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* weight_filtration_index_type p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* weight_filtration_index_type p N q d t) (σ i (B (h_loc_13883 ρ) k j)) *
          exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* weight_filtration_index_type p N q d t) (a b) * (ε *
        ∑ j, WittVector.map (C : (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* weight_filtration_index_type p N q d t)
            (σ i (B (h_loc_13883 ρ) k j)) * exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.y b j, i)) =
        ∑ b, WittVector.map (C : (PrimeLocalAnalysis.padic_matrix_set_transform p) →+* weight_filtration_index_type p N q d t) (a b) * exists_universal_support_polynomial p _
            (PrimeLocalAnalysis.padic_matrix_set_transform p) (auxiliary_variable_index_1.n ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (weight_filtration_index_type p N q d t)) (-a b) *
          matrix_entry_witt_lift p N q d t σ B h_loc_13883 M M₀ sec_103 j₁ j₂ (packing_count N q t + 1)
              ((.inl (ρ, k, b) : polynomial_block_index_type N q d), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [witt_coordinate_specialization, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, augmented_witt_lift_1, witt_matrix_coordinate, witt_coordinate_lift_of_vector, WittCoordinateLift.map, Fin.cases_succ,
        map_add, map_sum,
      map_mul, AlgHom.toRingHom_eq_coe, map_witt_constant, map_universal_witt_polynomial]
  have h3 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin N => (packing_count N q t + 1))
      (WittCoordinateLift.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => (packing_count N q t + 1)) z :
          (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin (N + 1) => packing_count N q t + 1) →+* weight_filtration_index_type p N q d t)
      (polynomial_atlas_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (packing_count N q t) N)) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun k => ∑ j, WittVector.map
          (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (weight_filtration_index_type p N q d t)) (pair_indexed_matrix k j) * w j) := by
    refine ev_eq_of_truncate_eq fun k => ?_
    show WittVector.truncate (packing_count N q t + 1) (WittVector.map
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin (N + 1) => (packing_count N q t + 1)) z :
            (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin (N + 1) => packing_count N q t + 1) →+* weight_filtration_index_type p N q d t)
      (witt_vector_transform p (packing_count N q t + 1) (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 0) * exists_universal_support_polynomial p _
          (PrimeLocalAnalysis.padic_matrix_set_transform p) k.succ)) = _
    rw [map_mul, map_witt_vector_transform, map_mul, truncate_witt_transform_congr (Nat.succ_pos _)
        (map_universal_witt_polynomial (packing_count N q t + 1) z 0),
      map_universal_witt_polynomial (packing_count N q t + 1) z k.succ, h_loc_8439, integral_linear_independence k, ← map_mul]
    refine congrArg (WittVector.truncate (packing_count N q t + 1)) ?_
    simp only [hw, hx, auxiliary_witt_lift, weight_le, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [matrix_atlas_transform, map_coordinate_eval, h3, show map_matrix_witt p N q d σ B i (h_loc_13883 ρ) = pair_indexed_matrix⁻¹ from rfl, h2, h1]
end h_arg_11654

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
