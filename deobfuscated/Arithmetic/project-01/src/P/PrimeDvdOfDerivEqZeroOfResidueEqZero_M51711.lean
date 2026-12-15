import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.coefficient_degree_condition
open Matrix

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem commuting_span_involution_bound {κ : Type} (k : ℕ) (a : Matrix κ ι ℤ) (m : ι → ℤ) :
    (fun i => (((a *ᵥ m) i : ℤ) : ZMod k)) = local_parameter (ZMod k) a *ᵥ fun i => ((m i : ℤ) : ZMod k) := by
  ext i; simp [mulVec, dotProduct]

theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {κ : Type} (k : ℕ) (m : κ → ℤ) : (fun i => ((m i : ℤ) : ZMod k)) = 0 ↔ ∃ q : κ → ℤ, m = k • q := by
  constructor
  · intro h
    choose q hq using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (m i) k).1 (congrFun h i)
    exact ⟨q, funext fun i => by simp [hq i]⟩
  · rintro ⟨q, rfl⟩; ext i; simp

theorem lift (k : ℕ) [NeZero k] (p : ι → ZMod k) : (fun i => (((p i).val : ℤ) : ZMod k)) = p := by
  ext i; simp

theorem proj (k : ℕ) [Fact k.Prime] (H : AddSubgroup (ι → ZMod k)) :
    ∃ P : Matrix ι ι (ZMod k), (∀ p, P *ᵥ p ∈ H) ∧ ∀ p ∈ H, P *ᵥ p = p := by
  let S := AddSubgroup.toZModSubmodule k H
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl S
  refine ⟨LinearMap.toMatrix' (Submodule.projection S q hq), fun p => ?_, fun p hp => ?_⟩
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_mem hq p
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact Submodule.projection_apply_left hq ⟨p, hp⟩

theorem eval_sum_elim_eq_algebra_map_mul {R : Type} [Ring R] (J A B C D : Matrix ι ι R) :
    fromBlocks A B C D * fromBlocks J 0 0 J = fromBlocks J 0 0 J * fromBlocks A B C D ↔
      A * J = J * A ∧ B * J = J * B ∧ C * J = J * C ∧ D * J = J * D := by
  simp [fromBlocks_multiply, fromBlocks_inj]

end gen

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem local_parameter_intertwines_1 (L : DerivationEmbeddingInvariance Γ ι) (a : Matrix ι ι ℤ) :
    a ∈ Hom L L ⊤ ↔ local_parameter ℝ a * L.j = L.j * local_parameter ℝ a ∧ ∀ s, local_parameter compatible_residues a * L.ρ s = L.ρ s * local_parameter compatible_residues a :=
  ⟨fun h => ⟨h.1, fun s => h.2 s trivial⟩, fun h => ⟨h.1, fun s _ => h.2 s⟩⟩

theorem block_mem_hom_iff (L : DerivationEmbeddingInvariance Γ ι) (A B C D : Matrix ι ι ℤ) :
    fromBlocks A B C D ∈ Hom (L.pol_100 L) (L.pol_100 L) ⊤ ↔
      A ∈ Hom L L ⊤ ∧ B ∈ Hom L L ⊤ ∧ C ∈ Hom L L ⊤ ∧ D ∈ Hom L L ⊤ := by
  have e : ∀ (R : Type) [Ring R], local_parameter R (fromBlocks A B C D) = fromBlocks (local_parameter R A) (local_parameter R B) (local_parameter R C) (local_parameter R D) :=
    fun R _ => fromBlocks_map _ _ _ _ _
  have h0 : fromBlocks A B C D ∈ Hom (L.pol_100 L) (L.pol_100 L) ⊤ ↔
      local_parameter ℝ (fromBlocks A B C D) * fromBlocks L.j 0 0 L.j = fromBlocks L.j 0 0 L.j * local_parameter ℝ (fromBlocks A B C D) ∧
      ∀ s, local_parameter compatible_residues (fromBlocks A B C D) * fromBlocks (L.ρ s) 0 0 (L.ρ s) =
        fromBlocks (L.ρ s) 0 0 (L.ρ s) * local_parameter compatible_residues (fromBlocks A B C D) := local_parameter_intertwines_1 (L.pol_100 L) _
  rw [h0, e, e, eval_sum_elim_eq_algebra_map_mul]
  simp only [eval_sum_elim_eq_algebra_map_mul, local_parameter_intertwines_1]
  constructor
  · rintro ⟨⟨a, b, c, d⟩, h⟩
    exact ⟨⟨a, fun s => (h s).1⟩, ⟨b, fun s => (h s).2.1⟩, ⟨c, fun s => (h s).2.2.1⟩, ⟨d, fun s => (h s).2.2.2⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a, b, c, d⟩, fun s => ⟨ha s, hb s, hc s, hd s⟩⟩

theorem exists_unit_scalar_local_factorization (L : DerivationEmbeddingInvariance Γ ι) : (1 : Matrix ι ι ℤ) ∈ Hom L L ⊤ := by
  rw [local_parameter_intertwines_1]; simp

def det_valuation_bound_of_submatrix (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : AddSubgroup (ι ⊕ ι → ZMod n) where
  carrier := {p | p ∘ Sum.inl = 0 ∧ p ∘ Sum.inr ∈ H}
  zero_mem' := ⟨rfl, H.zero_mem⟩
  add_mem' {a b} ha hb := ⟨by
    show a ∘ Sum.inl + b ∘ Sum.inl = 0
    rw [ha.1, hb.1, add_zero], H.add_mem ha.2 hb.2⟩
  neg_mem' {a} ha := ⟨by
    show -(a ∘ Sum.inl) = 0
    rw [ha.1, neg_zero], H.neg_mem ha.2⟩

theorem mem_block_subgroup_iff {n : ℕ+} {H : AddSubgroup (ι → ZMod n)} {p : ι ⊕ ι → ZMod n} :
    p ∈ det_valuation_bound_of_submatrix n H ↔ p ∘ Sum.inl = 0 ∧ p ∘ Sum.inr ∈ H := Iff.rfl

theorem stabilizer_of_matrix_approximation (L : DerivationEmbeddingInvariance Γ ι) (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (st : Stab L n H) :
    Stab (L.pol_100 L) n (det_valuation_bound_of_submatrix n H) := by
  intro s p hp
  rw [mem_block_subgroup_iff] at hp ⊢
  have e : pow_100 n ((L.pol_100 L).ρ s) = fromBlocks (pow_100 n (L.ρ s)) 0 0 (pow_100 n (L.ρ s)) := by
    show (fromBlocks (L.ρ s) 0 0 (L.ρ s)).map _ = _
    rw [fromBlocks_map]; rfl
  rw [e, fromBlocks_mulVec, hp.1]
  refine ⟨?_, ?_⟩
  · ext i; simp
  · simpa using st s _ hp.2

theorem trace_from_blocks {R : Type} [AddCommMonoid R] (A B C D : Matrix ι ι R) :
    (fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [trace, Fintype.sum_sum_type]

theorem off_diagonal_block_condition {n : ℕ+} (H : AddSubgroup (ι → ZMod n)) (x0 : Matrix ι ι ℤ)
    (h1 : ∀ p, local_parameter (ZMod n) x0 *ᵥ p ∈ H) (h2 : ∀ p ∈ H, local_parameter (ZMod n) x0 *ᵥ p = p) :
    preserves_product_and_polynomial n (det_valuation_bound_of_submatrix n H) (fromBlocks 0 ((n : ℕ) • (x0 - 1)) x0 0) := by
  intro m hm
  rw [mem_block_subgroup_iff] at hm
  obtain ⟨k, hk⟩ := (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n (m ∘ Sum.inl)).1 hm.1
  have wed_100 : (fun i => (((m ∘ Sum.inr) i : ℤ) : ZMod n)) ∈ H := hm.2
  have map_zeta_ratio_inv_action : local_parameter (ZMod n) (x0 - 1) = local_parameter (ZMod n) x0 - 1 := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  refine ⟨Sum.elim ((x0 - 1) *ᵥ (m ∘ Sum.inr)) (x0 *ᵥ k), ?_, ?_⟩
  · rw [mem_block_subgroup_iff]
    refine ⟨?_, ?_⟩
    · show (fun i => ((((x0 - 1) *ᵥ (m ∘ Sum.inr)) i : ℤ) : ZMod n)) = 0
      rw [commuting_span_involution_bound, map_zeta_ratio_inv_action, sub_mulVec, one_mulVec, h2 _ wed_100, sub_self]
    · show (fun i => (((x0 *ᵥ k) i : ℤ) : ZMod n)) ∈ H
      rw [commuting_span_involution_bound]; exact h1 _
  · rw [fromBlocks_mulVec, hk, zero_mulVec, zero_mulVec, zero_add, add_zero, smul_mulVec, mulVec_smul]
    ext (i | i) <;> rfl

theorem prime_specialization_of_uniformizer (adj : residue_ring_matrix_condition) (L : DerivationEmbeddingInvariance Γ ι) (χ : Γ → compatible_residues) (X : ℕ) (cont_diff_and_polynomial_of_linear_generators : GeneratedDegreeBound χ L) (avg : normalized_place_data (L.pol_100 L) ⊤ X) :
    coefficient_degree_condition L X := by
  intro n H st hn hX
  have : Fact (n : ℕ).Prime := ⟨hn⟩
  have padic_norm_nat_cast_pos : ((n : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 n.ne_zero
  obtain ⟨E, hE⟩ := cont_diff_and_polynomial_of_linear_generators
  have nd := (adj Γ ι L χ E ⊤ hE).2
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := proj (n : ℕ) H
  obtain ⟨x0, hx0⟩ : ∃ x0 : Matrix ι ι ℤ, local_parameter (ZMod n) x0 = P :=
    ⟨P.map fun a => ((a.val : ℕ) : ℤ), by ext i j; simp⟩
  obtain ⟨N, is_compatible_lie_extension, h_arg_234, hN⟩ := avg n (det_valuation_bound_of_submatrix n H) (stabilizer_of_matrix_approximation L n H st)
  obtain ⟨y, hy, eventually_residue_span_bound, ty⟩ := hN _ (off_diagonal_block_condition H x0 (by rw [hx0]; exact scaled_corrections_mem_valuation_subring) (by rw [hx0]; exact BinaryPolynomial_1))
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, y = fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks y).symm⟩
  obtain ⟨-, hB, hC, -⟩ := (block_mem_hom_iff L A B C D).1 hy
  have he : (n : ℕ) • C - B - ((n : ℕ) * N) • (1 : Matrix ι ι ℤ) ∈ Hom L L ⊤ :=
    sub_mem (sub_mem (nsmul_mem hC _) hB) (nsmul_mem (exists_unit_scalar_local_factorization L) _)
  have e0 := nd _ he (fun w hw => by
    have a1 := ty (fromBlocks 0 w 0 0) ((block_mem_hom_iff L _ _ _ _).2 ⟨zero_mem _, hw, zero_mem _, zero_mem _⟩)
    have a2 := ty (fromBlocks 0 0 w 0) ((block_mem_hom_iff L _ _ _ _).2 ⟨zero_mem _, zero_mem _, hw, zero_mem _⟩)
    simp only [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, fromBlocks_multiply, trace_from_blocks,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_zero, Matrix.one_mul] at a1 a2 ⊢
    simp only [nsmul_eq_mul, Nat.cast_mul] at a1 a2 ⊢
    linear_combination a2 - ((n : ℕ) : ℤ) * a1)
  have e1 : (n : ℕ) • C = B + ((n : ℕ) * N) • (1 : Matrix ι ι ℤ) := by
    rw [← sub_eq_zero, ← sub_sub]; exact e0
  have dedekind_valuation_condition_1 : ∀ p, local_parameter (ZMod n) C *ᵥ p ∈ H := by
    intro p
    obtain ⟨k, rfl⟩ : ∃ k : ι → ℤ, (fun i => ((k i : ℤ) : ZMod n)) = p := ⟨_, lift _ p⟩
    obtain ⟨m', hm', hy'⟩ := eventually_residue_span_bound (Sum.elim ((n : ℕ) • k) 0) (by
      rw [mem_block_subgroup_iff]
      refine ⟨(prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n _).2 ⟨k, Sum.elim_comp_inl _ _⟩, ?_⟩
      show (fun i => (((0 : ι → ℤ) i : ℤ) : ZMod n)) ∈ H
      rw [show (fun i => (((0 : ι → ℤ) i : ℤ) : ZMod n)) = 0 from funext fun i => by simp]
      exact H.zero_mem)
    rw [mem_block_subgroup_iff] at hm'
    have e2 : ∀ i, (C *ᵥ k) i = m' (Sum.inr i) := by
      intro i
      have := congrFun hy' (Sum.inr i)
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, mulVec_smul,
        Sum.elim_inr, Pi.smul_apply] at this
      simp only [nsmul_eq_mul] at this
      exact Int.eq_of_mul_eq_mul_left padic_norm_nat_cast_pos this
    have : local_parameter (ZMod n) C *ᵥ (fun i => ((k i : ℤ) : ZMod n)) = fun i => (((m' ∘ Sum.inr) i : ℤ) : ZMod n) := by
      rw [← commuting_span_involution_bound]; ext i; simp [e2 i]
    rw [this]; exact hm'.2
  have matrix_inv_and_det_derivative_formulas : ∀ p ∈ H, local_parameter (ZMod n) C *ᵥ p = N • p := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k : ι → ℤ, (fun i => ((k i : ℤ) : ZMod n)) = p := ⟨_, lift _ p⟩
    obtain ⟨m', hm', hy'⟩ := eventually_residue_span_bound (Sum.elim 0 k) (by
      rw [mem_block_subgroup_iff]; exact ⟨(prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n _).2 ⟨0, by ext i; simp⟩, hp⟩)
    rw [mem_block_subgroup_iff] at hm'
    obtain ⟨q, hq⟩ := (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n (m' ∘ Sum.inl)).1 hm'.1
    have hb : ∀ i, (B *ᵥ k) i = ((n : ℕ) : ℤ) * (((n : ℕ) : ℤ) * q i) := by
      intro i
      have h1 := congrFun hy' (Sum.inl i)
      have h2 := congrFun hq i
      simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
        Sum.elim_inl, Pi.smul_apply, Function.comp_apply] at h1 h2
      simp only [nsmul_eq_mul] at h1 h2
      rw [h1, h2]
    have hc : ∀ i, (C *ᵥ k) i = ((n : ℕ) : ℤ) * q i + N * k i := by
      intro i
      have := congrFun (congrArg (· *ᵥ k) e1) i
      simp only [smul_mulVec, add_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, hb i] at this
      simp only [nsmul_eq_mul, Nat.cast_mul] at this
      apply Int.eq_of_mul_eq_mul_left padic_norm_nat_cast_pos
      rw [this]; ring
    rw [← commuting_span_involution_bound]; ext i; simp [hc i]
  have lie_103 : (N : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h; have := Nat.le_of_dvd is_compatible_lie_extension h; omega
  have hs : ∀ (M : ℕ) p, local_parameter (ZMod n) (M • C) *ᵥ p = M • (local_parameter (ZMod n) C *ᵥ p) := by
    intro M p; rw [← smul_mulVec]; congr 1; ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply]
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  refine ⟨((N : ZMod n)⁻¹).val • C, nsmul_mem hC _, fun p => ?_, fun p hp => ?_⟩
  · rw [hs]; exact nsmul_mem (dedekind_valuation_condition_1 p) _
  · rw [hs, matrix_inv_and_det_derivative_formulas p hp]; ext i
    simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, ← mul_assoc, inv_mul_cancel₀ lie_103, one_mul]

end TorsionPoints_1.P.coefficient_degree_condition

theorem TorsionPoints_1.P.linear_dependence_of_minpoly_degree_bound (h_arg_11982 : TorsionPoints_1.residue_matrix_condition_6) (adj : TorsionPoints_1.residue_ring_matrix_condition) : TorsionPoints_1.valuation_extension_condition_17 :=
  fun _ _ _ _ _ L χ X cont_diff_and_polynomial_of_linear_generators avg => TorsionPoints_1.P.coefficient_degree_condition.prime_specialization_of_uniformizer adj L χ X cont_diff_and_polynomial_of_linear_generators avg
