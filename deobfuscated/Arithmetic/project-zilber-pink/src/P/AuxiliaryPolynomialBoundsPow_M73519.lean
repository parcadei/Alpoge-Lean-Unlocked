module

public import P.TensorPowerHeightBound_M38209
public import P.SquareCornerBounds_M96319

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.IntegralPrimeSums
variable {V : Type} {satisfies_polynomial_system_1 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)]
  [∀ v, Fintype (Wo v)]

abbrev polynomial_system_family (satisfies_polynomial_system_1 Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : IndependentTriple V m, Fin ν → satisfies_polynomial_system_1 s.1.2 × Wo s.1.2) → ℚ

abbrev triple_block_equiv (y : V → double_block_equiv) (m : ℕ) (s : IndependentTriple V m) : double_block_equiv := indexed_block_value y s.1

def polynomial_solution_bound (T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ) (m R ν : ℕ) (a : polynomial_system_family satisfies_polynomial_system_1 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((independent_triple_family T m R).exists_uniform_valuation_bound_of_is_algebraic ν).differential_family_estimate u θ

variable {T : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def auxiliary_polynomial_bounds_pow (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem integral_condition_product {a : ι → polynomial_system_family satisfies_polynomial_system_1 Wo m ν} (h : ∀ i, polynomial_solution_bound T m R ν (a i))
    (w : Fin n → ι) :
    polynomial_solution_bound T m R (n * ν) fun x => rational_array_evaluation a w fun s => auxiliary_polynomial_bounds_pow _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_loc_10794, he⟩ := Inv_100.exists_binary_weight_reduction (independent_triple_family T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  refine ⟨u', θ', h_loc_10794, funext fun x ↦ ?_⟩
  rw [he]
  simp only [rational_array_evaluation, ha]
  rfl

theorem polynomial_solution_bound.exists_unit_factorization_at_simple_root {a : polynomial_system_family satisfies_polynomial_system_1 Wo m ν} (h : polynomial_solution_bound T m R ν a) (h0 : a ≠ 0)
    (n : ℕ) :
    ∃ a' : polynomial_system_family satisfies_polynomial_system_1 Wo m (n * ν), polynomial_solution_bound T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : IndependentTriple V m → double_block_equiv), G.val (is_term_eval_section a' p) = n * G.val (is_term_eval_section a p) := by
  let a' : polynomial_system_family satisfies_polynomial_system_1 Wo m (n * ν) := fun x ↦
    rational_array_evaluation (fun _ : Unit ↦ a) (fun _ : Fin n ↦ ()) fun s ↦ auxiliary_polynomial_bounds_pow _ n ν (x s)
  have e : rational_weight_compatibility a' (exists_uniform_valuation_bound_of_is_algebraic n a) := rational_weight_compatibility.finite_blowup_sequence_of_relation (fun s ↦ auxiliary_polynomial_bounds_pow _ n ν) fun _ ↦ rfl
  exact ⟨a', integral_condition_product (fun _ ↦ h) _, e.2.exists_residue_specialization.local_factor_congruence (siegel_pow_ne_zero h0 n),
    fun G p ↦ (G.congr e p).trans (G.pow a p n)⟩

theorem uniform_bound_on_compact_flats [Nonempty V] (h0 : T ≠ 0) (y : V → double_block_equiv) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (h_loc_3150 : ∀ G ∈ K, differential_order_condition G T y c) (hs : ∀ G ∈ K, s < G.val (is_term_eval_section T y))
    (m : ℕ) :
    ∃ (r finset_spec : ℕ), 0 < finset_spec ∧ ∀ ν, finset_spec ∣ ν → ∃ a : Fin r → polynomial_system_family satisfies_polynomial_system_1 Wo m ν,
      (∀ i, polynomial_solution_bound T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (is_term_eval_section (a i) (triple_block_equiv y m)) := by
  classical
  have hM := pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (polynomial_solution_bound T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (is_term_eval_section b (triple_block_equiv y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos hM (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, eva_108, hei_109⟩ := flat_differential_order_estimate G h0 y (h_loc_3150 G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, eva_108⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu h_loc_6260 b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (is_term_eval_section (b G.1) (triple_block_equiv y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.continuous_coordinate_eval _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (polynomial_solution_bound T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (is_term_eval_section c (triple_block_equiv y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    obtain ⟨a', ha', hne', com_102⟩ := (hb G hG).1.exists_unit_factorization_at_simple_root (hb G hG).2 k
    refine ⟨a', ⟨ha', hne'⟩, fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [com_102]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ h_loc_6260 i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, h_ne_zero_631⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G h_ne_zero_631⟩

theorem word_evaluation_exp_bound {a : ι → polynomial_system_family satisfies_polynomial_system_1 Wo m ν} (ha : ∀ i, polynomial_solution_bound T m R ν (a i))
    {ord : V → ℕ} {h : ℝ} (hT : rational_family_order_bound T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(rational_array_evaluation a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  choose u θ hθ e using ha
  simp only [rational_array_evaluation, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k : Fin n, Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [e]; exact abs_eval_le_exp_height hT hR (hθ _) _
    _ = _ := by rw [Fin.prod_const, ← Real.exp_nat_mul]; ring_nf

theorem integral_congruence_estimate (F : Flat) (y : V → double_block_equiv) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ}
    (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (is_term_eval_section Y y) ≤ F.val (is_term_eval_section T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ),
      Flat.half_support_integral (triple_block_equiv y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → polynomial_system_family satisfies_polynomial_system_1 Wo m ν), (∀ i, polynomial_solution_bound T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, SquareCornerBounds F (triple_block_equiv y m) (rational_array_evaluation a w) B
        (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (H * ν * n)
        (ν * (m + 1) ^ Fintype.card V *
          (F.val (is_term_eval_section T y) + Flat.half_support_integral y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := integral_flat_evaluation_bound F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w ↦ ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := integral_condition_product ha w
  obtain ⟨b, h_loc_14671, h_le_1937, h_mem_1359, h_mem_1614⟩ := hH (n * ν) u θ hθ
  refine ⟨fun z ↦ b fun s ↦ (auxiliary_polynomial_bounds_pow _ n ν).symm (z s), fun z ↦ h_loc_14671 _,
    fun z ↦ (h_le_1937 _).trans_eq (by push_cast; ring_nf), fun z ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h_mem_1359 fun s ↦ (auxiliary_polynomial_bounds_pow _ n ν).symm (z s)
    exact ⟨k, by rw [← hk, ← congrFun he]; simp⟩
  have hres : BasedComparisonFamily _ b := BasedComparisonFamily.sub' (fun s ↦ (auxiliary_polynomial_bounds_pow _ n ν).symm) fun _ ↦ rfl
  have := h_mem_1614 (hres.local_factor_congruence hB)
  have := mul_le_mul_of_nonneg_left hε (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
    (Fintype.card V))
  refine (F.exists_residue_specialization hres _).trans ?_
  push_cast at *
  nlinarith

end Ari_102.FiniteConfigurations.IntegralPrimeSums
