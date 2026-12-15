import P.FinitePrefixPermutation_M81749
import P.PrimePowerModulusComparison_M67929
import P.AlgebraicRelationOfCofiniteSpecializat_M74198

noncomputable section
namespace w_arith.ValueGroupArithmetic.ValuationRestriction_3
open Classical w_arith.PolyValuations w_arith.BaseValGeom Polynomial IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem mul_inv_mem_bounded_indices {L : List F} {N : ℕ} (hN : 1 ≤ N) {x y : F} (hx : x ∈ L)
    (hy : y ∈ L) : x * y⁻¹ ∈ bounded_multi_indices N L := by
  by_cases hxy : x = y
  · subst hxy
    by_cases h0 : x = 0
    · subst h0
      obtain ⟨k, hk⟩ := List.mem_iff_get.1 hx
      refine ⟨Pi.single k 1, fun i => ?_, ?_⟩
      · by_cases h : i = k
        · subst h; simpa using (show (1 : ℤ) ≤ N by exact_mod_cast hN)
        · simp [h]
      · rw [Finset.prod_eq_single k]
        · simpa using hk.symm
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ k) h
    · rw [mul_inv_cancel₀ h0]
      exact ⟨0, fun i => by simp, by simp⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hx
  obtain ⟨l, rfl⟩ := List.mem_iff_get.1 hy
  have exists_compatible_local_transform : k ≠ l := fun h => hxy (by rw [h])
  refine ⟨fun i => if i = k then 1 else if i = l then -1 else 0, fun i => ?_, ?_⟩
  · have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    show |(if i = k then (1 : ℤ) else if i = l then -1 else 0)| ≤ N
    split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul k l exists_compatible_local_transform]
    · simp [exists_compatible_local_transform.symm]
    · intro c _ hc; simp [hc.1, hc.2]
    · intro h; exact absurd (Finset.mem_univ k) h
    · intro h; exact absurd (Finset.mem_univ l) h

variable {u : Valuation F Γ}

theorem ne_zero_and_lt_one_of_order_one (hu : Place_1 K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have e : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using hc)
  have a := hu.1 (algebraMap K F c)
  have b := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
  rw [← hx] at a b ⊢
  simp [eta_100, sum_109] at a b
  have : x = 1 := by
    apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
  simp [this]

theorem multiplier_one : eta_100 (1 : Γ) = 0 := by simp [eta_100] <;> rfl
theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by simp [sum_109] <;> rfl

theorem order_pos_of_valuation_lt_one (hu : Place_1 K u) {g : F} (hg : g ≠ 0) (h : u g < 1) : 0 < sum_109 (u g) := by
  have ne : u g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  by_contra b
  push_neg at b
  have : (1 : Γ) ≤ u g := (weight_le_of_valuation_le one_ne_zero ne).2 (Or.inr ⟨by rw [multiplier_one, hu.1 g], by rw [order_one_of_is_big_o]; exact b⟩)
  exact h.not_ge this

theorem order_neg_of_one_lt_valuation (hu : Place_1 K u) {g : F} (hg : g ≠ 0) (h : 1 < u g) : sum_109 (u g) < 0 := by
  have ne : u g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  by_contra b
  push_neg at b
  have : u g ≤ 1 := (weight_le_of_valuation_le ne one_ne_zero).2 (Or.inr ⟨by rw [multiplier_one, hu.1 g], by rw [order_one_of_is_big_o]; exact b⟩)
  exact h.not_ge this

theorem exists_place_div_lt_one {D : Derivation K F F} (hD : RegularDerivation D) {x y : F} (hy : y ≠ 0) (hm : x * D y - y * D x ≠ 0) :
    ∃ u : Valuation F Γ, Place_1 K u ∧ u (x / y) < 1 := by
  by_contra h
  push_neg at h
  have hx : x ≠ 0 := by rintro rfl; exact hm (by simp)
  obtain ⟨c, hc⟩ := hD.const (y / x) fun u hu => calc
    u (y / x) = u (y / x) * 1 := (mul_one _).symm
    _ ≤ u (y / x) * u (x / y) := mul_le_mul' le_rfl (h u hu)
    _ = u (y / x * (x / y)) := (map_mul _ _ _).symm
    _ = 1 := by rw [div_mul_div_comm, mul_comm y x, div_self (mul_ne_zero hx hy), map_one]
  have e : y = algebraMap K F c * x := by rw [← hc, div_mul_cancel₀ y hx]
  apply hm
  rw [e, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  ring

theorem exists_specialization_algebra [IsAlgClosed K] (hC : IsCurveFunctionField K F) (hu : Place_1 K u) {g : F} (hg0 : g ≠ 0) (hg : u g < 1)
    {y : F} (hy : u y ≤ 1) : ∃ c : K, u (y - algebraMap K F c) < 1 := by
  obtain ⟨⟨t0, exc_101, hfd⟩, dependent_of_height_axioms⟩ := hC
  have hk : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := fun c hc => ne_zero_and_lt_one_of_order_one hu hc
  have tr : ∀ s : F, (∃ c : K, s = t0 - algebraMap K F c) ∨ s = t0⁻¹ → Transcendental K s := by
    rintro s hs ha
    obtain ⟨c', hc'⟩ := dependent_of_height_axioms s ha
    rcases hs with ⟨c, rfl⟩ | rfl
    · exact exc_101 (by
        rw [show t0 = algebraMap K F (c' + c) by rw [map_add, hc', sub_add_cancel]]
        exact isAlgebraic_algebraMap _)
    · exact exc_101 (by
        rw [show t0 = algebraMap K F c'⁻¹ by rw [map_inv₀, hc', inv_inv]]
        exact isAlgebraic_algebraMap _)
  by_cases A : ∃ c0 : K, u (t0 - algebraMap K F c0) < 1
  · obtain ⟨c0, h1⟩ := A
    have e : K⟮t0 - algebraMap K F c0⟯ = K⟮t0⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        exact _root_.sub_mem (mem_adjoin_simple_self K t0) (IntermediateField.algebraMap_mem _ c0)
      · rw [adjoin_simple_le_iff]
        have := AddMemClass.add_mem (mem_adjoin_simple_self K (t0 - algebraMap K F c0)) (IntermediateField.algebraMap_mem K⟮t0 - algebraMap K F c0⟯ c0)
        rwa [sub_add_cancel] at this
    haveI : FiniteDimensional K⟮t0 - algebraMap K F c0⟯ F := e ▸ hfd
    exact valuation_of_transcendental_extension u hk (tr _ (Or.inl ⟨c0, rfl⟩)) h1 hy
  by_cases B : 1 < u t0
  · have h_ne_zero_354 : t0 ≠ 0 := fun z => exc_101 (z ▸ isAlgebraic_zero)
    have h1 : u t0⁻¹ < 1 := by
      rw [map_inv₀]
      have p : 0 < u t0 := zero_lt_one.trans B
      calc (u t0)⁻¹ = (u t0)⁻¹ * 1 := (mul_one _).symm
        _ < (u t0)⁻¹ * u t0 := mul_lt_mul_of_pos_left B (inv_pos.2 p)
        _ = 1 := inv_mul_cancel₀ p.ne'
    have e : K⟮t0⁻¹⟯ = K⟮t0⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact InvMemClass.inv_mem (mem_adjoin_simple_self K t0)
      · rw [adjoin_simple_le_iff]
        have := InvMemClass.inv_mem (mem_adjoin_simple_self K t0⁻¹)
        rwa [inv_inv] at this
    haveI : FiniteDimensional K⟮t0⁻¹⟯ F := e ▸ hfd
    exact valuation_of_transcendental_extension u hk (tr _ (Or.inr rfl)) h1 hy
  push_neg at A B
  exfalso
  have szp_100 : ∀ c : K, u (t0 - algebraMap K F c) = 1 := fun c => le_antisymm (u.map_sub_le B (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (A c)
  have exists_mvpolynomial_of_bivariate : ∀ P : K[X], P ≠ 0 → u (aeval t0 P) = 1 := fun P h0 => valuation_of_unit_differences u hk szp_100 _ P h0 rfl
  have hE : ∀ e : K⟮t0⟯, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K (e : F)).1 e.2
    have e0 : (e : F) ≠ 0 := fun z => he (Subtype.ext z)
    have tendsto_inv_pow_at_top_zero : aeval t0 r ≠ 0 := fun z => e0 (by rw [hrs, z, zero_div])
    have s0 : aeval t0 s ≠ 0 := fun z => e0 (by rw [hrs, z, div_zero])
    rw [hrs, map_div₀, exists_mvpolynomial_of_bivariate r (fun z => tendsto_inv_pow_at_top_zero (by rw [z, map_zero])), exists_mvpolynomial_of_bivariate s (fun z => s0 (by rw [z, map_zero])), div_one]
  have hI : IsIntegral K⟮t0⟯ g := Algebra.IsIntegral.isIntegral g
  have c0 := minpoly.coeff_zero_ne_zero hI hg0
  have ev := minpoly.aeval K⟮t0⟯ g
  rw [aeval_eq_sum_range, Finset.sum_range_succ'] at ev
  have hlt : u (∑ i ∈ Finset.range (minpoly K⟮t0⟯ g).natDegree,
      (minpoly K⟮t0⟯ g).coeff (i + 1) • g ^ (i + 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    have hc : u (algebraMap K⟮t0⟯ F ((minpoly K⟮t0⟯ g).coeff (i + 1))) ≤ 1 := by
      rcases eq_or_ne ((minpoly K⟮t0⟯ g).coeff (i + 1)) 0 with z | z
      · rw [z, map_zero, map_zero]; exact zero_le_one
      · exact (hE _ z).le
    have hp : u g ^ (i + 1) < 1 := by
      rw [pow_succ]; exact (mul_le_mul' (pow_le_one' hg.le i) le_rfl).trans_lt (by rwa [one_mul])
    exact (mul_le_mul' hc le_rfl).trans_lt (by rwa [one_mul])
  have h0 : u (algebraMap K⟮t0⟯ F ((minpoly K⟮t0⟯ g).coeff 0)) = 1 := hE _ c0
  rw [pow_zero, Algebra.smul_def, mul_one] at ev
  rw [eq_neg_of_add_eq_zero_right ev, Valuation.map_neg] at h0
  exact hlt.ne h0

end w_arith.ValueGroupArithmetic.ValuationRestriction_3
