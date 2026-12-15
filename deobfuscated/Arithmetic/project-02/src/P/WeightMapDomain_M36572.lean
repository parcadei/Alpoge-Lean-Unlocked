import P.TrivialPolynomialReduction_M00775
import P.ExistsUniformTraceBound_M44118

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients
open Ari_102.Pri_101.PolynomialElimination_2

private theorem coeff_kill_compl {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have eva_108 : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [eva_108]
  | add G H hG hH => simp [hG, hH]

private theorem weight_map_domain_2 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem sum_prime_powers_eq_refinement (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : Mat_100 dep) :
    weight (fun v : RelationTerm dep => p ^ v.1.2) a = ∑ l, exists_ring_maps_with_nilpotent_images p a l := by
  simp only [exists_ring_maps_with_nilpotent_images, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_eq_of_relation (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : Mat_100 dep}
    (h : exists_ring_maps_with_nilpotent_images p b = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p c) :
    weight (fun v : RelationTerm dep => p ^ v.1.2) b =
      weight (fun v : RelationTerm dep => p ^ v.1.2) a + weight (fun v : RelationTerm dep => p ^ v.1.2) c := by
  rw [sum_prime_powers_eq_refinement, sum_prime_powers_eq_refinement, sum_prime_powers_eq_refinement, h, ← Finset.sum_add_distrib]
  rfl

private theorem prime_power_le_coordinate_weight (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : Mat_100 dep} {u : RelationTerm dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ exists_ring_maps_with_nilpotent_images p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : RelationTerm dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [exists_ring_maps_with_nilpotent_images] using h

private theorem relation_weight_single (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : RelationTerm dep) (l : ι) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [exists_ring_maps_with_nilpotent_images, weight_single]

private theorem valuation_weight_add_1 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : Mat_100 dep} {v : RelationTerm dep} (ha : a ∈ (D p K I (X v)).support) :
    exists_ring_maps_with_nilpotent_images p (Finsupp.single v 1) = exists_ring_maps_with_nilpotent_images p a + exists_ring_maps_with_nilpotent_images p I := by
  obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def complement_variable_hom (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (RelationTerm dep)) :
    Pol_101 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (Pol_101 K dep) :=
  ((killCompl (R := Pol_101 K dep) Subtype.val_injective).restrictScalars K).comp (eventually_distance_bound_of_rationality p dep K)

private theorem coeff_complement_variable_hom {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (RelationTerm dep)) (Q : Pol_101 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (complement_variable_hom p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  coeff_kill_compl _ _ _

theorem exists_triangular_substitution_of_reduction : polynomial_degree_condition_9 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨complement_variable_hom p K S, ⟨fun v wed_100 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, coeff_complement_variable_hom S⟩
  · have h_mem_1658 : v ∈ S := by
      by_contra h
      exact wed_100 ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [coeff_complement_variable_hom, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, degree_zero_1]
      rfl
    · by_contra eva_108
      obtain ⟨a, ha⟩ := ne_zero_iff.1 eva_108
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (valuation_weight_add_1 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := prime_power_le_coordinate_weight p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [relation_weight_single, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v h_mem_1658 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, coeff_complement_variable_hom] at hβ
    rw [← weight_map_domain_2]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (relation_derivative_variable (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (Pol_101 K (exponent_vector r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_eq_of_relation p (valuation_weight_add_1 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constant_coeff_atlas_polynomial, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : RelationTerm (exponent_vector r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [coeff_complement_variable_hom] at ha
    obtain ⟨b, hb, e⟩ := exists_support_of_derivative_support ha
    rw [← weight_map_domain_2, ← weight_eq_of_relation p e]
    exact hQ b hb

end w_arith.MultivariatePolynomialCoefficients
