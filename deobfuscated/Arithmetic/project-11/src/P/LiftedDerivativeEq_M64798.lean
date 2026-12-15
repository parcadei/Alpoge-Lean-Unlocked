import P.MemWeightFiltrationMono_M23824
import P.ExistsUniformTraceBound_M44118
import P.MemIffSupportWeightLe_M28137
import Q.ArithmeticAction_M31110
import P.TruncateEqIffCoeffEq_M14500

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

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

theorem witt_coefficient_condition_prod_pow {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (z v)) :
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
def graded_polynomial_submodule (γ : ℤ) (s : ℝ) : Submodule K (IntegralPolynomialModel.polynomial_coordinate_index K n ι) := if (γ : ℝ) * polynomial_bound_constant_1 p n
    ≤ s then ⊤ else ⊥

theorem mem_graded_of_bound {γ : ℤ} {s : ℝ} {x : IntegralPolynomialModel.polynomial_coordinate_index K n ι} (h : (γ : ℝ) * polynomial_bound_constant_1
    p n ≤ s) :
    x ∈ graded_polynomial_submodule p K n ι γ s := by
  simp [graded_polynomial_submodule, h]

theorem eq_zero_of_weight_bound_failure {γ : ℤ} {s : ℝ} {x : IntegralPolynomialModel.polynomial_coordinate_index K n ι} (hx : x ∈ graded_polynomial_submodule
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * polynomial_bound_constant_1 p n ≤ s) : x = 0 := by
  simpa [graded_polynomial_submodule, h] using hx

variable (p K n ι) in
def polynomial_atlas_family : MultivariatePolynomial_2.Mri_100 (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n) :=
  ring_filtration_of_submodules p _ (graded_polynomial_submodule p K n ι) (mem_graded_of_bound (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * polynomial_bound_constant_1 p n ≤ s
    · by_cases h2 : (δ : ℝ) * polynomial_bound_constant_1 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * polynomial_bound_constant_1 p n ≤ s + t := by linarith
        simp [graded_polynomial_submodule, h1, h2, h3]
      · simp [graded_polynomial_submodule, h2]
    · simp [graded_polynomial_submodule, h1]

theorem mem_graded_at_rank_bound {γ : ℤ} {P : Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n} :
    P ∈ (polynomial_atlas_family p K n ι).F γ ↔ ∀ J, P.coeff J ∈ graded_polynomial_submodule p K n ι γ (finrank_adjoin_le_card_of_galois_labels p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def polynomial_atlas_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n) :=
  ring_filtration_of_submodules p _ (fun γ s => weight_filtration_1 p (fun _ : ι => n) K 1 (γ * polynomial_bound_constant_1 p n - s)) (one_mem_weight_filtration_zero_1 (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * polynomial_bound_constant_1 p n - (s + t) =
          (γ * polynomial_bound_constant_1 p n - s) + (δ * polynomial_bound_constant_1 p n - t) := by
        push_cast; ring
      change x * y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * polynomial_bound_constant_1 p n - (s + t))
      rw [e]; exact mul_mem_weight_filtration_add_2 hx hy

theorem local_bound_sub_rank {γ : ℤ} {P : Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n} :
    P ∈ (polynomial_atlas_filtration p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ weight_filtration_1 p (fun _ : ι => n) K 1 (γ * polynomial_bound_constant_1 p n - finrank_adjoin_le_card_of_galois_labels p 1 J) := Iff.rfl

theorem polynomial_atlas_filtration_monotone : Monotone (polynomial_atlas_filtration p K n ι).F := by
  intro γ δ h P hP
  refine local_bound_sub_rank.2 fun J => mem_weight_filtration_mono_2 ?_ (local_bound_sub_rank.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [polynomial_bound_nonneg (p := p) (n := n)]

variable (K) in
def witt_weight_submodule_2 (r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)) (lo hi e : ℝ) : Submodule K
    (IntegralPolynomialModel.polynomial_coordinate_index K n ι) :=
  (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    weight_filtration_1 p (fun _ : ι => n) K 1 e

variable {r : WittCoordinateLift p κ (IntegralPolynomialModel.polynomial_coordinate_index K n ι)}

private theorem weight_mul_le {dep : ι → ℕ} {a b : ℝ} :
    weight_filtration_1 p dep K 1 a * weight_filtration_1 p dep K 1 b ≤ weight_filtration_1 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_weight_filtration_add_2 hx hy

theorem witt_weight_submodule_sup_le {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : witt_weight_submodule_2 K r lo₁ hi₁ e₁ * witt_weight_submodule_2 K r lo₂ hi₂ e₂ ≤ witt_weight_submodule_2 K r lo hi e := by
  subst hl hh he
  have hw : (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo₁ ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 lo₂ ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨mul_mem_weighted_submodule ha.1 hb.1, mul_mem_weight_filtration_add_2 ha.2 hb.2⟩
  unfold witt_weight_submodule_2
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw weight_mul_le

theorem witt_weight_submodule_mono {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    witt_weight_submodule_2 K r lo hi e ≤ witt_weight_submodule_2 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (weighted_submodule_mono hl) (mem_weight_filtration_mono_2 hh)) hx) (mem_weight_filtration_mono_2 he hy)

theorem mul_mem_witt_weight_submodule {lo hi e e' : ℝ} {x y : IntegralPolynomialModel.polynomial_coordinate_index K n ι} (hx : x ∈ witt_weight_submodule_2 K r
    lo hi e)
    (hy : y ∈ weight_filtration_1 p (fun _ : ι => n) K 1 e') : x * y ∈ witt_weight_submodule_2 K r lo hi (e + e') := by
  have h : witt_weight_submodule_2 K r lo hi e * weight_filtration_1 p (fun _ : ι => n) K 1 e' ≤ witt_weight_submodule_2 K r lo hi (e + e') := by
    unfold witt_weight_submodule_2
    rw [mul_assoc]
    exact mul_le_mul' le_rfl weight_mul_le
  exact h (Submodule.mul_mem_mul hx hy)

theorem mem_witt_weight_submodule {lo hi e : ℝ} {x : IntegralPolynomialModel.polynomial_coordinate_index K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ weight_filtration_1 p (fun _ : ι => n) K 1 e) : x ∈ witt_weight_submodule_2 K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨one_mem_weighted_submodule hl, one_mem_weight_filtration_zero_1 hh⟩, by simp⟩ hx

variable (K r) in
def polynomial_model_filtration (c : ℝ) : MultivariatePolynomial_2.Mri_100 (Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n) :=
  ring_filtration_of_submodules p _
    (fun γ s => witt_weight_submodule_2 K r (γ * polynomial_bound_constant_1 p n - s) (γ * polynomial_bound_constant_1 p n) (c * (γ * polynomial_bound_constant_1 p n) - s))
    (mem_witt_weight_submodule (by simp) (by simp) (one_mem_weight_filtration_zero_1 (by simp))) fun γ δ s t =>
      witt_weight_submodule_sup_le (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem graded_parameter_difference {c : ℝ} {γ : ℤ} {P : Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n} :
    P ∈ (polynomial_model_filtration K r c).F γ ↔ ∀ J, P.coeff J ∈
      witt_weight_submodule_2 K r (γ * polynomial_bound_constant_1 p n - finrank_adjoin_le_card_of_galois_labels p 1 J) (γ * polynomial_bound_constant_1 p n)
        (c * (γ * polynomial_bound_constant_1 p n) - finrank_adjoin_le_card_of_galois_labels p 1 J) := Iff.rfl

theorem mem_rescaled_filtration {c : ℝ} {γ δ : ℤ} {P : Pol_101 (IntegralPolynomialModel.polynomial_coordinate_index K n ι) fun _ : ι => n}
    (hI : P ∈ (polynomial_atlas_family p K n ι).F γ) (hT : P ∈ (polynomial_atlas_filtration p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (polynomial_model_filtration K r c).F γ := by
  refine graded_parameter_difference.2 fun J => ?_
  by_cases h : (γ : ℝ) * polynomial_bound_constant_1 p n ≤ finrank_adjoin_le_card_of_galois_labels p 1 J
  · refine mem_witt_weight_submodule (by linarith) (mul_nonneg (by exact_mod_cast hγ) polynomial_bound_nonneg) ?_
    have := local_bound_sub_rank.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [eq_zero_of_weight_bound_failure (mem_graded_at_rank_bound.1 hI J) h]
    exact zero_mem _

end nonempty_fundamental_interval_measure

end ExplicitBounds_1.PolynomialDegreeBounds_1
