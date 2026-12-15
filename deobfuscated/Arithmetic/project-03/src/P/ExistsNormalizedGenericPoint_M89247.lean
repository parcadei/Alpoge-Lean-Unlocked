module
public import P.FilteredNilpotentGenerators_M14463

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]
  {F : Inv_100 K A (RelationTerm dep → ℕ)} {D : ℕ} {n : RelationTerm dep → ℕ → A}

variable (p c) in
structure FilteredNilpotentSystem (F : Inv_100 K A (RelationTerm dep → ℕ)) (D : ℕ) (n : RelationTerm dep → ℕ → A) (M : ℕ) (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.exi_108 (shift p D)).G (weighted_tuple_condition p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : exists_galois_equivariant_injection p c D n = ∏ l, ∏ i ∈ Finset.range M, factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem exists_lipschitz_remainder [DecidableEq ι] (T : Pol_101 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ exists_ring_maps_with_nilpotent_images p I l → T.coeff I = 0 := by
  obtain ⟨M₁, h₁⟩ := Finite.exists_le dep
  obtain ⟨M₂, h₂⟩ := Finite.exists_le fun q : T.support × ι => exists_ring_maps_with_nilpotent_images p q.1.1 q.2
  refine ⟨max M₁ M₂, fun l => (h₁ l).trans (le_max_left _ _), fun I l hI => ?_⟩
  by_contra h0
  have h3 := h₂ (⟨I, mem_support_iff.2 h0⟩, l)
  have h4 : max M₁ M₂ < p ^ max M₁ M₂ := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have h5 := le_max_right M₁ M₂
  dsimp only at h3
  omega

theorem FilteredNilpotentGenerators.exists_filtered_nilpotent_system (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) : ∃ M ν, FilteredNilpotentSystem p c F D n M ν := by
  obtain ⟨M, hM, hM'⟩ := exists_lipschitz_remainder (p := p) (exists_galois_equivariant_injection p c D n)
  obtain ⟨ν, h1, h2, h3⟩ := (h.witt_character_of_exponential_coefficients hc).exists_witt_coefficients_of_support_bound hc K M hM'
  exact ⟨M, ν, hM, fun l i => h.witt_character_filtration_bound _ (h1 l i), h2, h3⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem FilteredNilpotentSystem.map_gen_eq_mul (g : FilteredNilpotentSystem p c F D n M ν) (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (β : RelationTerm dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈ (F.exi_108 (shift p D)).G (adjoint_span_relation p (Finsupp.single β 1)) := by
  have hβ := β.2
  have hM := g.le β.1.1
  have hl : 0 < dep β.1.1 := by omega
  have h1 := prod_mem_weighted_filtration hc (char_cast_eq_zero K) weighted_tuple_additive_relation weighted_tuple_add (Finset.univ ×ˢ Finset.range M)
    (L := fun a => a.1) (e := fun a => a.2) (ν := fun a => ν a.1 a.2) (fun a _ => g.mem a.1 a.2)
    (fun a _ => g.nil a.1 a.2) hl (dep β.1.1 - 1 - β.1.2)
  rw [Finset.prod_product, ← g.eq, Finset.sum_eq_single (β.1.1, dep β.1.1 - 1 - β.1.2)
    (fun a _ ha => ite_eq_right fun e => ha (Prod.ext e.1 e.2))
    (fun ha => absurd (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (by dsimp only; omega)⟩) ha),
    ite_eq_left ⟨rfl, rfl⟩] at h1
  refine (F.exi_108 _).mono (fun _ => adjoint_span_degree_condition.local_matrix_condition_single) ?_
  simpa using sub_mem (h.witt_shift_difference_mem_filtration hc β hl) h1

theorem FilteredNilpotentSystem.lead (g : FilteredNilpotentSystem p c F D n M ν) (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (a : Mat_100 dep) :
    ∏ β : RelationTerm dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.exi_108 (shift p D)).G (adjoint_span_relation p a) := by
  have hle : ∀ a s : Mat_100 dep, adjoint_span_relation p a s → LocalMatrixAlgebraData p a s := fun _ _ h => ⟨h.1, h.2.le⟩
  have hn : ∀ β, n β D ∈ (F.exi_108 (shift p D)).G (LocalMatrixAlgebraData p (Finsupp.single β 1)) := fun β =>
    (F.exi_108 _).mono (by rintro _ rfl; rw [pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩) (h.mem_shifted_weight_space β 0)
  have := (F.exi_108 (shift p D)).filtered_sum_congr local_matrix_additive_relation hle local_matrix_condition_add Finset.univ
    (fun β _ => (F.exi_108 _).pow_mem_witt_evaluation_submodule local_matrix_additive_relation (hn β) (a β))
    fun β _ => (F.exi_108 _).pow_sub_pow_mem_filtration local_matrix_additive_relation hle local_matrix_condition_add (hn β) (g.map_gen_eq_mul h hc β) (a β)
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single] using this

omit [DecidableEq ι] in
theorem relation_term_prod_reindex {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : RelationTerm dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun β _ => ⟨β.1.1, β.1.2⟩) (fun β _ => by simpa using β.2) (fun β _ γ _ e => ?_)
    (fun a ha => ⟨exists_bounded_monomial_representation a.1 a.2 (by simpa using ha), Finset.mem_univ _, rfl⟩) fun _ _ => rfl
  exact Subtype.ext (Prod.ext (congrArg (·.1) e) (congrArg (·.2) e))

theorem FilteredNilpotentSystem.exi_109 (g : FilteredNilpotentSystem p c F D n M ν) (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (z : ι → ℤ) :
    ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : RelationTerm dep, ∏ k ∈ Finset.range (β.1.2 + 1), witt_coordinate_eval_1 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := finite_place_prime_pos (p := p)
  have height_linear_forms_le : ∀ w w' : RelationTerm dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i => witt_coordinate_eval_1 c (dep l) (z l : WittVector p A) (ν l i) with he
  have h1 : ∏ β : RelationTerm dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [relation_term_prod_reindex fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (integer_witt_lift p A z) (exists_galois_equivariant_injection p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    exact Finset.prod_congr rfl fun i _ => eval_witt_character (char_cast_eq_zero K) z l i _
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_universal_filtration _ fun l _ => F.prod_mem_universal_filtration _ fun i _ =>
      witt_coordinate_eval_integer_mem hc.zero (F.pow_mem_unrestricted (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_sub_one_mem height_linear_forms_le _ fun l _ => F.prod_sub_one_mem height_linear_forms_le _ fun i hi => ?_
    refine witt_coordinate_eval_sub_one_mem hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.pow_mem_unrestricted (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact height_linear_forms_le _ _ (hs.log_sum_le_weighted_fibre_sum (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [← h.witt_coordinate_sum_expansion hc, h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => height_linear_forms_le w w' hw) h4 h3

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
