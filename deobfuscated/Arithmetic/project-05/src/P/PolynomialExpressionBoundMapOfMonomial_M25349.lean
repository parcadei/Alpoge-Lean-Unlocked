module
public import P.MatrixConditionOfLevelBound_M46474

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialFiberCharts

theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem aeval_aeval_int {σ τ S : Type} [CommRing S] [Algebra k S] (f : τ → S) (g : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) : aeval f (aeval g p) = aeval (fun i => aeval f (g i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem quotient_aeval {σ : Type} (J : Ideal (MvPolynomial (Fin (r + 1)) k)) (f : σ → MvPolynomial (Fin (r + 1)) k)
    (p : MvPolynomial σ k) : Ideal.Quotient.mk J (aeval f p) = aeval (fun i => Ideal.Quotient.mk J (f i)) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, comp_aeval]

theorem aeval_eq_of_sub_mem_span {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : ∀ j, aeval x (ρ j) = 0) {p q : MvPolynomial (Fin (r + 1)) k} (h : p - q ∈ Ideal.span (Set.range ρ)) :
    aeval x p = aeval x q := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.2 (hx j)
  have := RingHom.mem_ker.1 (hle h)
  rwa [map_sub, sub_eq_zero] at this

theorem is_homogeneous_of_degree_eq {σ : Type} {p : MvPolynomial σ k} {m n : ℕ} (h : p.IsHomogeneous m) (e : m = n) :
    p.IsHomogeneous n :=
  e ▸ h

variable (F : PolynomialFiberCharts ρ)

theorem coordinate_is_homogeneous (d : Fin (F.r₁ + 1)) : (F.Φ d).IsHomogeneous F.D := by
  rw [F.eq_mul d]
  exact is_homogeneous_of_degree_eq ((isHomogeneous_X k (F.exists_chart_for_parameter_fiber d)).mul (F.degree_witness_eq d))
    (by have := F.pos; omega)

theorem variable_mul_pow_homogeneous (b l : Fin (r + 1)) :
    (X l * X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (1 * F.D) := by
  exact is_homogeneous_of_degree_eq ((isHomogeneous_X k l).mul
    (show (X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (F.D - 1) from isHomogeneous_X_pow _ _))
    (by have := F.pos; omega)

def polynomial_expression_bound_map_of_monomials (b l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.exists_homogeneous_lift_mod_span 1 (F.variable_mul_pow_homogeneous b l)).choose

theorem is_homogeneous_map_coeff_linear (b l : Fin (r + 1)) : (F.polynomial_expression_bound_map_of_monomials b l).IsHomogeneous 1 :=
  (F.exists_homogeneous_lift_mod_span 1 (F.variable_mul_pow_homogeneous b l)).choose_spec.1

theorem linear_fraction_generator_congr (b l : Fin (r + 1)) :
    aeval F.Φ (F.polynomial_expression_bound_map_of_monomials b l) - X l * X b ^ (F.D - 1) ∈ Ideal.span (Set.range ρ) :=
  (F.exists_homogeneous_lift_mod_span 1 (F.variable_mul_pow_homogeneous b l)).choose_spec.2

def weighted_norm_mul_le (c : Fin (F.r₁ + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.exists_homogeneous_lift_mod_span (F.D - 1) ((F.degree_witness_eq c).pow F.D)).choose

theorem homogeneous_weighted_norm (c : Fin (F.r₁ + 1)) : (F.weighted_norm_mul_le c).IsHomogeneous (F.D - 1) :=
  (F.exists_homogeneous_lift_mod_span (F.D - 1) ((F.degree_witness_eq c).pow F.D)).choose_spec.1

theorem weighted_norm_congr_pow (c : Fin (F.r₁ + 1)) :
    aeval F.Φ (F.weighted_norm_mul_le c) - F.polynomial_list_entry c ^ F.D ∈ Ideal.span (Set.range ρ) :=
  (F.exists_homogeneous_lift_mod_span (F.D - 1) ((F.degree_witness_eq c).pow F.D)).choose_spec.2

def exists_geometric_bound_of_generators (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.polynomial_expression_bound_map_of_monomials (F.exists_chart_for_parameter_fiber c) l * F.weighted_norm_mul_le c

theorem generator_polynomial_homogeneous (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : (F.exists_geometric_bound_of_generators c l).IsHomogeneous F.D := by
  exact is_homogeneous_of_degree_eq ((F.is_homogeneous_map_coeff_linear (F.exists_chart_for_parameter_fiber c) l).mul (F.homogeneous_weighted_norm c))
    (by have := F.pos; omega)

theorem chart_coordinate_congr_1 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.exists_geometric_bound_of_generators c l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * (X (F.exists_chart_for_parameter_fiber c) ^ (F.D - 1) * F.polynomial_list_entry c ^ F.D)) := by
  rw [exists_geometric_bound_of_generators, map_mul, map_mul, Ideal.Quotient.eq.2 (F.linear_fraction_generator_congr _ l), Ideal.Quotient.eq.2 (F.weighted_norm_congr_pow c),
    ← map_mul, mul_assoc]

theorem indexed_power_relation_mem_span (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    aeval F.Φ (F.exists_geometric_bound_of_generators c l) - X l * (X (F.exists_chart_for_parameter_fiber c) ^ (F.D - 1) * F.polynomial_list_entry c ^ F.D) ∈ Ideal.span (Set.range ρ) :=
  Ideal.Quotient.eq.1 (F.chart_coordinate_congr_1 c l)

abbrev polynomial_data_4 : Type := Fin (F.r₁ + 1) ⊕ (Fin (F.r₁ + 1) × Fin F.n₀) ⊕ (Fin (F.r₁ + 1) × Fin (F.r₁ + 1))

def rational_shadow_estimate : F.polynomial_data_4 → MvPolynomial (Fin (F.r₁ + 1)) k
  | .inl c => F.polynomial_expression_bound_map_of_monomials (F.exists_chart_for_parameter_fiber c) (F.exists_chart_for_parameter_fiber c) * F.weighted_norm_mul_le c - X c ^ F.D
  | .inr (.inl (c, j)) => aeval (F.exists_geometric_bound_of_generators c) (ρ (F.eqn j))
  | .inr (.inr (c, d)) => X d * X c ^ (F.D * F.D) - F.polynomial_expression_bound_map_of_monomials (F.exists_chart_for_parameter_fiber c) (F.exists_chart_for_parameter_fiber c) * aeval (F.exists_geometric_bound_of_generators c) (F.Φ d)

def polynomial_data_card : ℕ := Fintype.card F.polynomial_data_4

def cubic_splitting_height_estimate (i : Fin F.polynomial_data_card) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.rational_shadow_estimate ((Fintype.equivFin F.polynomial_data_4).symm i)

theorem exists_homogeneous_shadow (hρ : Homogeneous_1 ρ) (i : F.polynomial_data_4) : ∃ e, (F.rational_shadow_estimate i).IsHomogeneous e := by
  have hD := F.pos
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · have h1 : (F.polynomial_expression_bound_map_of_monomials (F.exists_chart_for_parameter_fiber c) (F.exists_chart_for_parameter_fiber c) * F.weighted_norm_mul_le c).IsHomogeneous F.D := by
      convert (F.is_homogeneous_map_coeff_linear _ _).mul (F.homogeneous_weighted_norm c) using 1
      omega
    exact ⟨F.D, h1.sub (isHomogeneous_X_pow _ _)⟩
  · obtain ⟨e, he⟩ := hρ (F.eqn j)
    exact ⟨F.D * e, he.aeval _ (F.generator_polynomial_homogeneous c)⟩
  · exact ⟨1 + F.D * F.D, ((isHomogeneous_X k d).mul (isHomogeneous_X_pow _ _)).sub
      ((F.is_homogeneous_map_coeff_linear _ _).mul ((F.coordinate_is_homogeneous d).aeval _ (F.generator_polynomial_homogeneous c)))⟩

theorem homogeneous_cubic_splitting (hρ : Homogeneous_1 ρ) : Homogeneous_1 F.cubic_splitting_height_estimate :=
  fun i => F.exists_homogeneous_shadow hρ _

theorem aeval_shadow_mem_span (hρ : Homogeneous_1 ρ) (i : F.polynomial_data_4) :
    aeval F.Φ (F.rational_shadow_estimate i) ∈ Ideal.span (Set.range ρ) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hl : ∀ b l, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.polynomial_expression_bound_map_of_monomials b l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * X b ^ (F.D - 1)) := fun b l => Ideal.Quotient.eq.2 (F.linear_fraction_generator_congr b l)
  have hΦ : ∀ d, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.Φ d) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.exists_chart_for_parameter_fiber d)) * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.polynomial_list_entry d) := fun d => by
    rw [F.eq_mul, map_mul]
  have hsub : ∀ (e : ℕ) (p : MvPolynomial (Fin (r + 1)) k), p.IsHomogeneous e → ∀ c,
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (aeval (F.exists_geometric_bound_of_generators c) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.exists_chart_for_parameter_fiber c) ^ (F.D - 1) * F.polynomial_list_entry c ^ F.D) ^ e * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) p := by
    intro e p hp c
    rw [aeval_aeval_int, quotient_aeval]
    have : (fun l => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.exists_geometric_bound_of_generators c l))) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.exists_chart_for_parameter_fiber c) ^ (F.D - 1) * F.polynomial_list_entry c ^ F.D) •
          fun l : Fin (r + 1) => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l : MvPolynomial (Fin (r + 1)) k) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [F.chart_coordinate_congr_1, map_mul, mul_comm]
    rw [this, aeval_smul_of_is_homogeneous hp, ← quotient_aeval, aeval_X_left_apply]
  obtain ⟨D', hD⟩ : ∃ D' : ℕ, F.D = D' + 1 := ⟨F.D - 1, by have := F.pos; omega⟩
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · simp only [rational_shadow_estimate, map_sub, map_mul, map_pow, aeval_X, hl, hΦ,
      Ideal.Quotient.eq.2 (F.weighted_norm_congr_pow c)]
    rw [hD, Nat.add_sub_cancel]
    ring
  · simp only [rational_shadow_estimate]
    obtain ⟨e, he⟩ := hρ (F.eqn j)
    rw [hsub e _ he, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (F.eqn j))), mul_zero]
  · simp only [rational_shadow_estimate, map_sub, map_mul, map_pow, aeval_X]
    rw [hsub _ _ (F.coordinate_is_homogeneous d) c]
    simp only [map_mul, map_pow, hl, hΦ]
    rw [hD, Nat.add_sub_cancel]
    ring

def EtaleSolution (T : PolynomialGroupFunctor ρ) {R : Type} [CommRing R] [Algebra k R] (P : T.WittCoordinateLift R) (c : Fin (F.r₁ + 1))
    (z : Fin (F.r₁ + 1) → R) : Prop :=
  z c = 1 ∧ ∃ x u, T.EtaleSolution P (F.exists_chart_for_parameter_fiber c) x ∧ ∀ d, z d = u * aeval x (F.Φ d)

theorem aeval_cubic_splitting_eq_zero (hρ : Homogeneous_1 ρ) {T : PolynomialGroupFunctor ρ} {R : Type} [CommRing R] [Algebra k R]
    {P : T.WittCoordinateLift R} {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (h : F.EtaleSolution T P c z) (i : Fin F.polynomial_data_card) :
    aeval z (F.cubic_splitting_height_estimate i) = 0 := by
  obtain ⟨-, x, u, hx, hz⟩ := h
  obtain ⟨-, h_loc_25062⟩ := T.etale_solution_reindex_iff hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  obtain ⟨e, he⟩ := F.exists_homogeneous_shadow hρ ((Fintype.equivFin F.polynomial_data_4).symm i)
  change aeval z (F.rational_shadow_estimate _) = 0
  rw [hz', aeval_smul_of_is_homogeneous he, ← aeval_aeval_int,
    aeval_eq_of_sub_mem_span h_loc_25062 (q := 0) (by rw [sub_zero]; exact F.aeval_shadow_mem_span hρ _), map_zero, mul_zero]

theorem exists_etale_solution {T : PolynomialGroupFunctor ρ} (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) {R : Type} [CommRing R] [Algebra k R]
    {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (hc : z c = 1) (hz : ∀ i, aeval z (F.cubic_splitting_height_estimate i) = 0) :
    ∃ P, F.EtaleSolution T P c z := by
  have hrel : ∀ i, aeval z (F.rational_shadow_estimate i) = 0 := fun i => by
    have := hz (Fintype.equivFin F.polynomial_data_4 i)
    change aeval z (F.rational_shadow_estimate ((Fintype.equivFin F.polynomial_data_4).symm (Fintype.equivFin F.polynomial_data_4 i))) = 0 at this
    rwa [Equiv.symm_apply_apply] at this
  have hxb : aeval z (F.exists_geometric_bound_of_generators c (F.exists_chart_for_parameter_fiber c)) = 1 := by
    have := hrel (.inl c)
    simp only [rational_shadow_estimate, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, sub_eq_zero] at this
    rw [exists_geometric_bound_of_generators, map_mul, this]
  have hx0 : ∀ i, aeval (fun l => aeval z (F.exists_geometric_bound_of_generators c l)) (ρ (F.eqn i)) = 0 := fun i => by
    have := hrel (.inr (.inl (c, i)))
    rwa [rational_shadow_estimate, aeval_aeval_int] at this
  have hx : ∀ j, aeval (fun l => aeval z (F.exists_geometric_bound_of_generators c l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range fun i => ρ (F.eqn i)) ≤
        RingHom.ker (aeval (fun l => aeval z (F.exists_geometric_bound_of_generators c l)) : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.2 (hx0 i)
    exact RingHom.mem_ker.1 (hle (F.mem_span j))
  obtain ⟨P, hP⟩ := T.exists_etale_solution (hT (F.exists_chart_for_parameter_fiber c)) hxb hx
  refine ⟨P, hc, _, aeval z (F.polynomial_expression_bound_map_of_monomials (F.exists_chart_for_parameter_fiber c) (F.exists_chart_for_parameter_fiber c)), hP, fun d => ?_⟩
  have := hrel (.inr (.inr (c, d)))
  simp only [rational_shadow_estimate, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, mul_one, sub_eq_zero] at this
  rw [this, aeval_aeval_int]

theorem normalized_etale_chart_solution {T : PolynomialGroupFunctor ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.WittCoordinateLift R} {c : Fin (F.r₁ + 1)}
    {z : Fin (F.r₁ + 1) → R} {x : Fin (r + 1) → R} {u : R} (hx : T.EtaleSolution P (F.exists_chart_for_parameter_fiber c) x) (hc : z c = 1)
    (hz : ∀ d, z d = u * aeval x (F.Φ d)) : x = fun l => aeval z (F.exists_geometric_bound_of_generators c l) := by
  obtain ⟨hxb, h_loc_25062⟩ := T.etale_solution_reindex_iff hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  have hu : u * aeval x (F.polynomial_list_entry c) = 1 := by
    have := hz c
    rw [hc, F.eq_mul, map_mul, aeval_X, hxb, one_mul] at this
    exact this.symm
  funext l
  rw [hz', aeval_smul_of_is_homogeneous (F.generator_polynomial_homogeneous c l), ← aeval_aeval_int,
    aeval_eq_of_sub_mem_span h_loc_25062 (F.indexed_power_relation_mem_span c l)]
  simp only [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end PolynomialFiberCharts
end Corollaries_1.LogCotangent_1
