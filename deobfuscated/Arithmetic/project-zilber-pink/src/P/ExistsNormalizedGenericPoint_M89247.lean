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
structure FilteredNilpotentSystem (F : Inv_100 K A (RelationTerm dep → ℕ)) (D : ℕ) (n : RelationTerm dep → ℕ → A) (M : ℕ)
    (ν : ι → ℕ → A) : Prop where
  le : ∀ l, dep l ≤ M
  mem : ∀ l i, ν l i ∈ (F.exi_108 (shift p D)).G (weighted_tuple_condition p (Pi.single l (p ^ i)))
  nil : ∀ l i, ν l i ^ p ^ dep l = 0
  eq : exists_galois_equivariant_injection p c D n = ∏ l, ∏ i ∈ Finset.range M, factorial_mem_prime_of_log_norm_bound p dep c l i (ν l i)

omit [DecidableEq ι] in
theorem exists_lipschitz_remainder [DecidableEq ι] (T : Pol_101 A dep) :
    ∃ M, (∀ l, dep l ≤ M) ∧ ∀ I l, p ^ M ≤ exists_ring_maps_with_nilpotent_images p I l → T.coeff I = 0 := by
  obtain ⟨N, hN⟩ := (T.support.image fun I => ∑ l, exists_ring_maps_with_nilpotent_images p I l).exists_le
  refine ⟨N + ∑ l, dep l, fun l => le_add_left (Finset.single_le_sum (by simp) (Finset.mem_univ l)),
    fun I l h => by_contra fun hI => ?_⟩
  have := (Finset.single_le_sum (f := exists_ring_maps_with_nilpotent_images p I) (by simp) (Finset.mem_univ l)).trans
    (hN _ (Finset.mem_image_of_mem _ (mem_support_iff.2 hI)))
  have := Nat.lt_pow_self (n := N + ∑ l, dep l) (Fact.out : p.Prime).one_lt
  omega

theorem FilteredNilpotentGenerators.exists_filtered_nilpotent_system (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) : ∃ M ν, FilteredNilpotentSystem p c F D n M ν := by
  obtain ⟨M, hd, hM⟩ := exists_lipschitz_remainder (p := p) (exists_galois_equivariant_injection p c D n)
  obtain ⟨ν, hm, hn, e⟩ := (h.witt_character_of_exponential_coefficients hc).exists_witt_coefficients_of_support_bound hc K M hM
  exact ⟨M, ν, hd, fun l i => h.witt_character_filtration_bound _ (hm l i), hn, e⟩

variable {M : ℕ} {ν : ι → ℕ → A}

theorem FilteredNilpotentSystem.map_gen_eq_mul (g : FilteredNilpotentSystem p c F D n M ν) (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (β : RelationTerm dep) :
    ν β.1.1 (dep β.1.1 - 1 - β.1.2) - n β D ∈
      (F.exi_108 (shift p D)).G (adjoint_span_relation p (Finsupp.single β 1)) := by
  have hl : 0 < dep β.1.1 := (Nat.zero_le _).trans_lt β.2
  have hi : dep β.1.1 - 1 - β.1.2 < M := by have := β.2; have := g.le β.1.1; omega
  have h1 := prod_mem_weighted_filtration (c := c) hc (char_cast_eq_zero K) weighted_tuple_additive_relation weighted_tuple_add
    (F := F.exi_108 (shift p D)) (Finset.univ ×ˢ Finset.range M)
    (fun a _ => g.mem a.1 a.2) (fun a _ => g.nil a.1 a.2) hl
    (dep β.1.1 - 1 - β.1.2)
  simp only [Finset.prod_product, ← g.eq, Finset.sum_product_right, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.mem_range, hi, if_true] at h1
  have h2 := sub_mem (h.witt_shift_difference_mem_filtration hc β hl) h1
  rw [sub_sub_sub_cancel_left] at h2
  exact (F.exi_108 _).mono (fun _ hs => adjoint_span_degree_condition.local_matrix_condition_single hs) h2

theorem FilteredNilpotentSystem.lead (g : FilteredNilpotentSystem p c F D n M ν) (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (a : Mat_100 dep) :
    ∏ β : RelationTerm dep, ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β - ∏ β, n β D ^ a β ∈
      (F.exi_108 (shift p D)).G (adjoint_span_relation p a) := by
  have hy : ∀ β, n β D ∈ (F.exi_108 (shift p D)).G (LocalMatrixAlgebraData p (Finsupp.single β 1)) := fun β =>
    (F.exi_108 _).mono (fun s hs => by rw [hs, pow_zero]; exact ⟨fun _ => rfl, le_rfl⟩)
      (h.mem_shifted_weight_space β 0)
  have key := (F.exi_108 (shift p D)).filtered_sum_congr (R' := adjoint_span_relation p) local_matrix_additive_relation (fun _ _ h => ⟨h.1, h.2.le⟩)
    local_matrix_condition_add Finset.univ (a := fun β => a β • Finsupp.single β 1)
    (x := fun β => ν β.1.1 (dep β.1.1 - 1 - β.1.2) ^ a β) (y := fun β => n β D ^ a β)
    (fun β _ => (F.exi_108 _).pow_mem_witt_evaluation_submodule local_matrix_additive_relation (hy β) _) fun β _ =>
      (F.exi_108 _).pow_sub_pow_mem_filtration (R' := adjoint_span_relation p) local_matrix_additive_relation (fun _ _ h => ⟨h.1, h.2.le⟩) local_matrix_condition_add (hy β)
        (g.map_gen_eq_mul h hc β) _
  simpa only [Finsupp.smul_single_one, Finsupp.univ_sum_single] using key

omit [DecidableEq ι] in
theorem relation_term_prod_reindex {R : Type} [CommMonoid R] (g : ι → ℕ → R) :
    ∏ β : RelationTerm dep, g β.1.1 β.1.2 = ∏ l, ∏ k ∈ Finset.range (dep l), g l k := by
  refine Eq.trans ?_ (Finset.prod_sigma Finset.univ (fun l => Finset.range (dep l))
    (fun x => g x.1 x.2))
  exact Finset.prod_bij' (fun β _ => ⟨β.1.1, β.1.2⟩) (fun x hx => ⟨(x.1, x.2), by simpa using hx⟩)
    (fun β _ => by simpa using β.2) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

private theorem relation_term_product_bound {S : (RelationTerm dep → ℕ) → Prop} (hS : ∀ w w', S w → S (w + w'))
    (E : ι → ℕ → A) (hE : ∀ l i, E l i ∈ F.G fun _ => True)
    (hle_121 : ∀ l i, dep l ≤ i → E l i - 1 ∈ F.G S) (hM : ∀ l, dep l ≤ M) :
    ∏ β : RelationTerm dep, E β.1.1 (dep β.1.1 - 1 - β.1.2) - ∏ l, ∏ i ∈ Finset.range M, E l i ∈ F.G S := by
  have e : ∀ l, ∏ i ∈ Finset.range M, E l i =
      (∏ k ∈ Finset.range (dep l), E l (dep l - 1 - k)) * ∏ i ∈ Finset.Ico (dep l) M, E l i :=
    fun l => by rw [Finset.prod_range_reflect (E l), Finset.prod_range_mul_prod_Ico _ (hM l)]
  rw [relation_term_prod_reindex fun l k => E l (dep l - 1 - k), Finset.prod_congr rfl fun l _ => e l,
    Finset.prod_mul_distrib, show ∀ x q : A, x - x * q = -((q - 1) * x) from fun _ _ => by ring]
  exact neg_mem (F.mul (fun w w' hw _ => hS w w' hw)
    (F.prod_sub_one_mem hS _ fun l _ => F.prod_sub_one_mem hS _ fun i hi =>
      hle_121 l i (Finset.mem_Ico.1 hi).1)
    (F.prod_mem_universal_filtration _ fun l _ => F.prod_mem_universal_filtration _ fun i _ => hE l _))

theorem FilteredNilpotentSystem.exi_109 (g : FilteredNilpotentSystem p c F D n M ν) (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (z : ι → ℤ) :
    ∏ β : RelationTerm dep, witt_coordinate_eval_1 c (dep β.1.1) (z β.1.1 : WittVector p A)
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) -
      ∏ β : RelationTerm dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        witt_coordinate_eval_1 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  rw [← h.witt_coordinate_sum_expansion hc z, g.eq]
  simp only [map_prod, eval_witt_character (char_cast_eq_zero (A := A) K)]
  refine relation_term_product_bound (fun w w' hw => hw.trans (Finset.sum_le_sum fun β _ => by gcongr; simp))
    (fun l i => witt_coordinate_eval_1 c (dep l) (z l : WittVector p A) (ν l i))
    (fun l i => witt_coordinate_eval_integer_mem (p := p) hc.zero
      (F.pow_mem_unrestricted (F.mono (fun _ _ => trivial) (g.mem l i))) _ _)
    (fun l i hi => witt_coordinate_eval_sub_one_mem (p := p) hc.zero (fun s => ?_) _ _) g.le
  have := (F.exi_108 (shift p D)).pow_mem_witt_evaluation_submodule weighted_tuple_additive_relation (g.mem l i) (s + 1)
  rw [← Pi.single_smul, smul_eq_mul] at this
  refine F.mono ?_ this
  rintro w ⟨s', hs', rfl⟩
  exact hs'.log_sum_le_weighted_fibre_sum ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi).trans
    (Nat.le_mul_of_pos_left _ s.succ_pos)) D

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
