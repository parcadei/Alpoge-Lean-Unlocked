import P.ValuationPowDegreeLeOfTotalDegreeLe_M23488
import P.ExistsUniformTraceBound_M44118
import Q.ArithmeticAction_M31110
import P.TruncateEqIffCoeffEq_M14500

section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.PolynomialTranslation
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem eq_zero_of_mem_support_const {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem weighted_rank_zero (ω : ι → ℝ) : finrank_adjoin_le_card_of_galois_labels p ω (0 : Mat_100 dep) = 0 := by
  rw [finrank_adjoin_le_card_of_galois_labels, map_zero]

theorem adjoin_rank_subadditivity (ω : ι → ℝ) (a b : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p ω (a + b) = finrank_adjoin_le_card_of_galois_labels p ω a + finrank_adjoin_le_card_of_galois_labels p ω b := by
  rw [finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, finrank_adjoin_le_card_of_galois_labels, map_add]

theorem weight_single_relation (v : RelationTerm dep) : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) = exists_monic_division_degree_bound p v := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem constant_mem_unit_weight_filtration {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun a ha => by rw [eq_zero_of_mem_support_const ha, weighted_rank_zero]; exact hγ

theorem mem_weighted_polynomial_submodule {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω γ :=
  mem_filtration_iff_support.2 fun a ha => by rw [eq_zero_of_mem_support_const ha, weighted_rank_zero]; exact hγ

theorem one_mem_weight_filtration_zero_1 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ := by
  rw [← C_1]; exact constant_mem_unit_weight_filtration 1 hγ

theorem one_mem_weighted_submodule {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K ω γ := by
  rw [← C_1]; exact mem_weighted_polynomial_submodule 1 hγ

theorem variable_mem_weight_filtration_const_two [Nontrivial K] {γ : ℝ} (v : RelationTerm dep) (h : exists_monic_division_degree_bound p v ≤ γ) :
    (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 γ :=
  mem_iff_support_weight_le.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, weight_single_relation]; exact h

theorem mem_unit_weight_polynomial_submodule [Nontrivial K] {γ : ℝ} (v : RelationTerm dep) (h : γ ≤ exists_monic_division_degree_bound p v) :
    (X v : Pol_101 K dep) ∈ weighted_polynomial_submodule_1 p dep K 1 γ :=
  mem_filtration_iff_support.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, weight_single_relation]; exact h

theorem mem_weight_filtration_mono_2 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

theorem weighted_submodule_mono {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : weighted_polynomial_submodule_1 p dep K ω γ ≤ weighted_polynomial_submodule_1 p dep K ω γ' :=
  fun _ hQ => mem_filtration_iff_support.2 fun a ha => h.trans (mem_filtration_iff_support.1 hQ a ha)

end degrees

section h_arg_1607
variable {S σ : Type} [CommRing S]

theorem pow_mem_filtration (Φ : MultivariatePolynomial_2.Mri_100 S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem prod_pow_mem_filtration_1 (Φ : MultivariatePolynomial_2.Mri_100 S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact Φ.mul (pow_mem_filtration Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem witt_coefficient_condition_prod_pow {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (z v)) :
    MultivariatePolynomial_2.witt_coefficient_condition Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (1 : WittVector p S))
  | insert v s wed_100 ih =>
    rw [Finset.prod_insert wed_100, Finset.sum_insert wed_100]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).ideal_morphism_transport (by push_cast; ring)

end h_arg_1607

section generated_cotangent_of_homogeneous_system
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def relation_solution_submodule (M : ℝ → Submodule K A) : AddSubgroup (Pol_101 A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (finrank_adjoin_le_card_of_galois_labels p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem mem_filtered_polynomials_iff {M : ℝ → Submodule K A} {P : Pol_101 A dep} :
    P ∈ relation_solution_submodule p M ↔ ∀ J, P.coeff J ∈ M (finrank_adjoin_le_card_of_galois_labels p 1 J) := Iff.rfl

variable (p dep)

def ring_filtration_of_submodules (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : MultivariatePolynomial_2.Mri_100 (Pol_101 A dep) where
  F γ := relation_solution_submodule p (M γ)
  one := mem_filtered_polynomials_iff.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, weighted_rank_zero]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := mem_filtered_polynomials_iff.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have blo_104 : finrank_adjoin_le_card_of_galois_labels p 1 x.1 + finrank_adjoin_le_card_of_galois_labels p 1 x.2 = finrank_adjoin_le_card_of_galois_labels p 1 J := by
      rw [← adjoin_rank_subadditivity, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (mem_filtered_polynomials_iff.1 ha x.1) (mem_filtered_polynomials_iff.1 hb x.2))
    rwa [blo_104] at this

end generated_cotangent_of_homogeneous_system

section nonempty_fundamental_interval_measure
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def polynomial_bound_constant_1 : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem polynomial_bound_nonneg : 0 ≤ polynomial_bound_constant_1 p n := by
  unfold polynomial_bound_constant_1; positivity

theorem lifted_derivative_eq (v : RelationTerm fun _ : ι => n) : exists_monic_division_degree_bound p v = (p : ℝ) ^ v.1.2 * polynomial_bound_constant_1 p n := by
  simp only [exists_monic_division_degree_bound, polynomial_bound_constant_1]; ring

variable (p K n ι) in
def graded_polynomial_submodule (γ : ℤ) (s : ℝ) : Submodule K (AnalyticCoordinateData K n ι) := if (γ : ℝ) * polynomial_bound_constant_1 p n ≤ s then ⊤ else ⊥

theorem mem_graded_of_bound {γ : ℤ} {s : ℝ} {x : AnalyticCoordinateData K n ι} (h : (γ : ℝ) * polynomial_bound_constant_1 p n ≤ s) :
    x ∈ graded_polynomial_submodule p K n ι γ s := by
  simp [graded_polynomial_submodule, h]

theorem eq_zero_of_weight_bound_failure {γ : ℤ} {s : ℝ} {x : AnalyticCoordinateData K n ι} (hx : x ∈ graded_polynomial_submodule p K n ι γ s)
    (h : ¬ (γ : ℝ) * polynomial_bound_constant_1 p n ≤ s) : x = 0 := by
  simpa [graded_polynomial_submodule, h] using hx

variable (p K n ι) in
def polynomial_atlas_family : MultivariatePolynomial_2.Mri_100 (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) :=
  ring_filtration_of_submodules p _ (graded_polynomial_submodule p K n ι) (mem_graded_of_bound (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * polynomial_bound_constant_1 p n ≤ s
    · by_cases h2 : (δ : ℝ) * polynomial_bound_constant_1 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * polynomial_bound_constant_1 p n ≤ s + t := by linarith
        simp [graded_polynomial_submodule, h1, h2, h3]
      · simp [graded_polynomial_submodule, h2]
    · simp [graded_polynomial_submodule, h1]

theorem mem_graded_at_rank_bound {γ : ℤ} {P : Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n} :
    P ∈ (polynomial_atlas_family p K n ι).F γ ↔ ∀ J, P.coeff J ∈ graded_polynomial_submodule p K n ι γ (finrank_adjoin_le_card_of_galois_labels p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def polynomial_atlas_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) :=
  ring_filtration_of_submodules p _ (fun γ s => weight_filtration_1 p (fun _ : ι => n) K 1 (γ * polynomial_bound_constant_1 p n - s))
      (one_mem_weight_filtration_zero_1 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * polynomial_bound_constant_1 p n - (s + t) =
          (γ * polynomial_bound_constant_1 p n - s) + (δ * polynomial_bound_constant_1 p n - t) := by
        push_cast; ring
      show x * y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * polynomial_bound_constant_1 p n - (s + t))
      rw [e]; exact mul_mem_weight_filtration_add_2 hx hy

theorem local_bound_sub_rank {γ : ℤ} {P : Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n} :
    P ∈ (polynomial_atlas_filtration p K n ι).F γ ↔ ∀ J, P.coeff J ∈ weight_filtration_1 p (fun _ : ι => n) K 1
        (γ * polynomial_bound_constant_1 p n - finrank_adjoin_le_card_of_galois_labels p 1 J) := Iff.rfl

theorem polynomial_atlas_filtration_monotone : Monotone (polynomial_atlas_filtration p K n ι).F := fun γ δ h _ hP => local_bound_sub_rank.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine mem_weight_filtration_mono_2 ?_ (local_bound_sub_rank.1 hP J)
  nlinarith [polynomial_bound_nonneg (p := p) (n := n)]

variable (K) in
def witt_weight_submodule_2 (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (lo hi e : ℝ) : Submodule K (AnalyticCoordinateData K n ι) :=
  (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    weight_filtration_1 p (fun _ : ι => n) K 1 e

variable {r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)}

theorem witt_weight_submodule_sup_le {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : witt_weight_submodule_2 K r lo₁ hi₁ e₁ * witt_weight_submodule_2 K r lo₂ hi₂ e₂ ≤ witt_weight_submodule_2 K r lo hi e := by
  subst hl hh he
  unfold witt_weight_submodule_2
  rw [mul_mul_mul_comm]
  have h1 : (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo₁ ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo₂ ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mul_mem_weighted_submodule (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mul_mem_weight_filtration_add_2 (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : weight_filtration_1 p (fun _ : ι => n) K 1 e₁ * weight_filtration_1 p (fun _ : ι => n) K 1 e₂ ≤
      weight_filtration_1 p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mul_mem_weight_filtration_add_2 ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem witt_weight_submodule_mono {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    witt_weight_submodule_2 K r lo hi e ≤ witt_weight_submodule_2 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (weighted_submodule_mono hl) (mem_weight_filtration_mono_2 hh)) hx) (mem_weight_filtration_mono_2 he hy)

theorem mul_mem_witt_weight_submodule {lo hi e e' : ℝ} {x y : AnalyticCoordinateData K n ι} (hx : x ∈ witt_weight_submodule_2 K r lo hi e)
    (hy : y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 e') : x * y ∈ witt_weight_submodule_2 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold witt_weight_submodule_2 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mul_mem_weight_filtration_add_2 ha hb :
      weight_filtration_1 p (fun _ : ι => n) K 1 e * weight_filtration_1 p (fun _ : ι => n) K 1 e' ≤
              weight_filtration_1 p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem mem_witt_weight_submodule {lo hi e : ℝ} {x : AnalyticCoordinateData K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 e) : x ∈ witt_weight_submodule_2 K r lo hi e := by
  have h1 : (1 : AnalyticCoordinateData K n ι) ∈ (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨one_mem_weighted_submodule hl, one_mem_weight_filtration_zero_1 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def polynomial_model_filtration (c : ℝ) : MultivariatePolynomial_2.Mri_100 (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) :=
  ring_filtration_of_submodules p _ (fun γ s => witt_weight_submodule_2 K r (γ * polynomial_bound_constant_1 p n - s) (γ * polynomial_bound_constant_1 p n)
      (c * (γ * polynomial_bound_constant_1 p n) - s))
    (mem_witt_weight_submodule (by simp) (by simp) (one_mem_weight_filtration_zero_1 (by simp))) fun γ δ s t =>
      witt_weight_submodule_sup_le (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem graded_parameter_difference {c : ℝ} {γ : ℤ} {P : Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n} :
    P ∈ (polynomial_model_filtration K r c).F γ ↔ ∀ J, P.coeff J ∈
      witt_weight_submodule_2 K r (γ * polynomial_bound_constant_1 p n - finrank_adjoin_le_card_of_galois_labels p 1 J) (γ * polynomial_bound_constant_1 p n)
          (c * (γ * polynomial_bound_constant_1 p n) - finrank_adjoin_le_card_of_galois_labels p 1 J) := Iff.rfl

theorem mem_rescaled_filtration {c : ℝ} {γ δ : ℤ} {P : Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n}
    (hI : P ∈ (polynomial_atlas_family p K n ι).F γ)
    (hT : P ∈ (polynomial_atlas_filtration p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (polynomial_model_filtration K r c).F γ :=
  graded_parameter_difference.2 fun J => by
    by_cases h : (γ : ℝ) * polynomial_bound_constant_1 p n ≤ finrank_adjoin_le_card_of_galois_labels p 1 J
    · refine mem_witt_weight_submodule (by linarith) (mul_nonneg (by exact_mod_cast hγ) polynomial_bound_nonneg) ?_
      have := local_bound_sub_rank.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [eq_zero_of_weight_bound_failure (mem_graded_at_rank_bound.1 hI J) h]; exact zero_mem _

end nonempty_fundamental_interval_measure

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem map_witt_polynomial_eval_1 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (witt_vector_mv_polynomial_eval p K x P) = witt_vector_mv_polynomial_eval p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (witt_vector_mv_polynomial_eval p K x) =
      witt_vector_mv_polynomial_eval p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [witt_vector_mv_polynomial_eval, WittVector.map_coeff, hφ]
    · simp [witt_vector_mv_polynomial_eval]
  exact RingHom.congr_fun e P

theorem witt_eval_coeff_lt {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (witt_vector_mv_polynomial_eval p K x P).coeff j = (witt_vector_mv_polynomial_eval p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (witt_vector_mv_polynomial_eval p K x) =
      (WittVector.truncate N).comp (witt_vector_mv_polynomial_eval p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [witt_vector_mv_polynomial_eval]) fun i => by simpa [witt_vector_mv_polynomial_eval] using h i
  exact MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def lift_of_trivial_reduction : WittCoordinateLift p ι (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) :=
  WittCoordinateLift.map (C : AnalyticCoordinateData K n ι →+* Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) (exists_universal_support_polynomial p (fun _ : ι => n) K)

variable (p K n ι) in
def transform_witt_lift : WittCoordinateLift p ι (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) :=
  lift_of_trivial_reduction p K n ι + exists_universal_support_polynomial p (fun _ : ι => n) (AnalyticCoordinateData K n ι)

theorem witt_eval_coeff_eq (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    eventually_distance_bound_of_rationality p (fun _ : ι => n) K ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) P).coeff j) =
      (witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) P).coeff j := by
  have h1 : eventually_distance_bound_of_rationality p (fun _ : ι => n) K ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (transform_witt_lift p K n ι) :
          AnalyticCoordinateData K n ι →+* Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n)
        (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, map_witt_polynomial_eval_1 _ (fun a => by simp)]
  exact witt_eval_coeff_lt (fun l => truncate_eval_universal_witt (transform_witt_lift p K n ι) l) P hj

theorem universal_support_polynomial_eval_1 (P : MvPolynomial ι (WittVector p K)) :
    witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) P =
      WittVector.map (C : AnalyticCoordinateData K n ι →+* Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n)
          (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) P) :=
  (map_witt_polynomial_eval_1 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem witt_coefficient_condition_zero_1 {m : ℕ} (a : WittVector p (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n)) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_family p K n ι) 0 m a := fun j _ => mem_graded_at_rank_bound.2 fun J => mem_graded_of_bound (by
  have := degree_nonneg_of_effective (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem universal_coordinate_witt_coeff_bound {m : ℕ} (hm : m < n) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_family p K n ι) 1 m (exists_universal_support_polynomial p (fun _ : ι => n) (AnalyticCoordinateData K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine mem_graded_at_rank_bound.2 fun J => ?_
  classical
  rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine mem_graded_of_bound ?_
    rw [← h, weight_single_relation, lifted_derivative_eq]
    simp [MultivariatePolynomialTheory.relation_term_of_lt]
  · exact zero_mem _

theorem constant_mem_atlas_filtration_zero (a : K) :
    algebraMap K (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) a ∈ (polynomial_atlas_filtration p K n ι).F 0 := local_bound_sub_rank.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, weighted_rank_zero, MvPolynomial.algebraMap_eq]; exact constant_mem_unit_weight_filtration a (by simp)
  · exact zero_mem _

theorem trivial_reduction_lift_witt_coeff_bound {m : ℕ} (hm : m < n) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 1 m (lift_of_trivial_reduction p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine local_bound_sub_rank.2 fun J => ?_
    classical
    simp only [lift_of_trivial_reduction, WittCoordinateLift.map, WittVector.map_coeff,
        MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, weighted_rank_zero, sub_zero]
      refine variable_mem_weight_filtration_const_two _ (le_of_eq ?_)
      rw [lifted_derivative_eq]; simp [MultivariatePolynomialTheory.relation_term_of_lt]
    · exact zero_mem _

theorem universal_coordinate_atlas_coeff_bound {m : ℕ} (hm : m < n) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 1 m (exists_universal_support_polynomial p (fun _ : ι => n) (AnalyticCoordinateData K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine local_bound_sub_rank.2 fun J => ?_
  classical
  rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, weight_single_relation, lifted_derivative_eq]
    exact one_mem_weight_filtration_zero_1 (by simp [MultivariatePolynomialTheory.relation_term_of_lt])
  · exact zero_mem _

theorem transform_witt_lift_filtered {m : ℕ} (hm : m < n) (l : ι) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 1 m (transform_witt_lift p K n ι l) :=
  (trivial_reduction_lift_witt_coeff_bound hm l).add (universal_coordinate_atlas_coeff_bound hm l)

theorem witt_coefficients_of_degree_bound {m : ℕ} {z : ι → WittVector p (Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n)}
    (hz : ∀ l, MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) c m (witt_vector_mv_polynomial_eval p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  rw [witt_vector_mv_polynomial_eval, eval₂Hom_monomial]
  have h1 : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    MultivariatePolynomial_2.witt_coefficient_condition.algebraic_relation_of_cofinite_specializations (fun w => constant_mem_atlas_filtration_zero w) (P.coeff a)
  have h2 := witt_coefficient_condition_prod_pow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono polynomial_atlas_filtration_monotone ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem witt_column_lift_eval {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_family p K n ι) 1 m (witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) P - witt_vector_mv_polynomial_eval p K
        (lift_of_trivial_reduction p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [witt_vector_mv_polynomial_eval, eval₂Hom_C, sub_self]; exact MultivariatePolynomial_2.witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) (P * X l) - witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) (P * X l) =
        witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) P * exists_universal_support_polynomial p (fun _ : ι => n) (AnalyticCoordinateData K n ι) l +
          (witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) P - witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) P) * lift_of_trivial_reduction p K n
              ι l := by
      simp only [map_mul, witt_vector_mv_polynomial_eval, eval₂Hom_X', transform_witt_lift, Pi.add_apply]
      ring
    rw [e]
    exact (((witt_coefficient_condition_zero_1 _).mul (universal_coordinate_witt_coeff_bound hm l)).ideal_morphism_transport (zero_add 1)).add
      ((hP.mul (witt_coefficient_condition_zero_1 _)).ideal_morphism_transport (add_zero 1))

theorem coeff_mem_witt_weight_submodule_1 {r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * polynomial_bound_constant_1 p n) (hh : (p : ℝ) ^ j * polynomial_bound_constant_1 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ witt_weight_submodule_2 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (MultivariatePolynomialTheory.relation_term_of_lt i j hj), Submodule.mem_inf.2
      ⟨mem_unit_weight_polynomial_submodule _ (by rw [lifted_derivative_eq]; exact hl), variable_mem_weight_filtration_const_two _ (by rw [lifted_derivative_eq]; exact hh)⟩, by
        exact ev_variable r _⟩
  have h := Submodule.mul_mem_mul h1 (one_mem_weight_filtration_zero_1 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem coordinate_mem_filtration_prime_power {r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : Pol_101 (AnalyticCoordinateData K n ι) fun _ : ι => n) ∈ (polynomial_model_filtration K r c).F (1 * (p : ℤ) ^ j) :=
  graded_parameter_difference.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, weighted_rank_zero, sub_zero, sub_zero]
      exact coeff_mem_witt_weight_submodule_1 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) polynomial_bound_nonneg))
    · exact zero_mem _

theorem universal_eval_coeff_mem_filtration (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    eventually_distance_bound_of_rationality p (fun _ : ι => n) K ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (polynomial_model_filtration K (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [witt_eval_coeff_eq _ hj]
  have hT : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_atlas_filtration p K n ι) c (n - 1)
      (witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) (F i) - witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (witt_coefficients_of_degree_bound (transform_witt_lift_filtered hm) c _ (hF i)).add
      (witt_coefficients_of_degree_bound (trivial_reduction_lift_witt_coeff_bound hm) c _ (hF i)).exi_106
  have hG : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_filtration K (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) (F i) - witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) (F i)) := fun j' hj' =>
    mem_rescaled_filtration (witt_column_lift_eval hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : MultivariatePolynomial_2.witt_coefficient_condition (polynomial_model_filtration K (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) (F i)) := fun j' hj' => by
    rw [universal_support_polynomial_eval_1, WittVector.map_coeff]
    exact coordinate_mem_filtration_prime_power (r := fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) (F i) +
      (witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) (F i) - witt_vector_mv_polynomial_eval p K (lift_of_trivial_reduction p K n ι) (F i)) =
      witt_vector_mv_polynomial_eval p K (transform_witt_lift p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem universal_eval_weight_bound (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : Mat_100 fun _ : κ => n) :
    eventually_distance_bound_of_rationality p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (polynomial_model_filtration K (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prod_pow_mem_filtration_1 _ a.support _ (fun v => a v) _ fun v _ =>
      universal_eval_coeff_mem_filtration F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem adjoint_weight_eq_scaled_weight (a : Mat_100 fun _ : κ => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * polynomial_bound_constant_1 p n := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [lifted_derivative_eq]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem galois_label_rank_bound [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : Mat_100 fun _ : ι => n) (a : Mat_100 fun _ : κ => n)
    (global_bound_of_local_estimates : t ≤ finrank_adjoin_le_card_of_galois_labels p 1 a)
    (hak : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k) {B : AnalyticCoordinateData K n ι} (hB : B ∈ weight_filtration_1 p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      witt_weight_submodule_2 K (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => n) K) (F i)) (t - finrank_adjoin_le_card_of_galois_labels p 1 I) k
          (b + c * k) := by
  classical
  rw [derivative_mul_antidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : finrank_adjoin_le_card_of_galois_labels p 1 x.1 + finrank_adjoin_le_card_of_galois_labels p 1 x.2 = finrank_adjoin_le_card_of_galois_labels p 1 I := by
    rw [← adjoin_rank_subadditivity, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := graded_parameter_difference.1 (universal_eval_weight_bound F c hF a) x.1
  rw [← adjoint_weight_eq_scaled_weight] at h1
  have h3 := mul_mem_witt_weight_submodule h1 (derivative_mem_weight_filtration_2 x.2 hB)
  have hx1 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 x.1 := degree_nonneg_of_effective (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 x.2 := degree_nonneg_of_effective (ω := 1) (fun _ => zero_le_one) _
  have h_loc_24255 : (c : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact witt_weight_submodule_mono (by linarith) hak (by linarith) h3

end exists_surjective_witt_lift

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.PolynomialTranslation

namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition PolynomialTranslation

theorem integral_witt_polynomial_model : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    witt_weight_filtration_derivative_bound p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (galois_label_rank_bound F c k t b hF I a
      (mem_filtration_iff_support.1 (Submodule.mem_inf.1 hQ).1 a ha) (mem_iff_support_weight_le.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
