import P.ArithmeticVectorSubgroup_M13966

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix

namespace lattice_index_product_bound

variable {F : Type} [Field F] [NumberField F]

theorem valuation_sum_mul_pow_le_one {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem valuation_mul_vec_le_one {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine valuation_sum_mul_pow_le_one v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem valuation_le_one_of_is_integral (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem integral_of_finite_places_le_one_2 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have wed_100 := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at wed_100
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast wed_100)
  exact RingOfIntegers.isIntegral_coe y

end lattice_index_product_bound

open scoped Classical in
open lattice_index_product_bound in
theorem lattice_index_le_product : lattice_index_product_bound := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ finite_place_constraint_set M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ finite_place_constraint_set M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ finite_place_constraint_set M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have h_mem_1890 : ∀ v ∈ T, v ≠ w := fun v wed_100 h => hw (h ▸ wed_100)
  have h_cont_111 := hΦ w (Finset.mem_insert_self w T)
  have h_le_4792 : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v wed_100 =>
    hΦ v (Finset.mem_insert_of_mem wed_100)
  have hint : ∀ a ∈ arithmetic_vector_subgroup F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    valuation_le_one_of_is_integral v (ha k)
  have hA₁ : arithmetic_vector_subgroup F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v wed_100 l => valuation_mul_vec_le_one v _ a (h_le_4792 v wed_100) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : arithmetic_vector_subgroup F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v wed_100 l => by
      rw [Finset.mem_singleton.1 wed_100]
      exact valuation_mul_vec_le_one w _ a h_cont_111 (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨combine_arithmetic_bounds, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v wed_100 l => ?_, fun v wed_100 k => hout v (fun h => wed_100
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
    · exact valuation_mul_vec_le_one v _ a h_cont_111 (hout v hw) l
    · exact combine_arithmetic_bounds v wed_100 l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨combine_arithmetic_bounds, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v wed_100 l => ?_, fun v wed_100 k => hout v (fun h => wed_100
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
    · exact combine_arithmetic_bounds v (Finset.mem_singleton_self v) l
    · exact valuation_mul_vec_le_one v _ a (h_le_4792 v wed_100)
        (hout v fun h => h_mem_1890 v wed_100 (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = arithmetic_vector_subgroup F n := by
    refine le_antisymm (fun a ha k => integral_of_finite_places_le_one_2 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, h_arg_1032⟩ := (m₂ a).1 ha.1
    obtain ⟨-, h_arg_702⟩ := (m₁ a).1 ha.2
    by_cases wed_100 : v ∈ T
    · exact h_arg_1032 v (fun h => h_mem_1890 v wed_100 (Finset.mem_singleton.1 h)) k
    · exact h_arg_702 v wed_100 k
  change (arithmetic_vector_subgroup F n).relIndex G₁ * (arithmetic_vector_subgroup F n).relIndex G₂ ≤
    (arithmetic_vector_subgroup F n).relIndex G₃
  have e₁ : (arithmetic_vector_subgroup F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (arithmetic_vector_subgroup F n).relIndex G₁ * (arithmetic_vector_subgroup F n).relIndex G₂
      = (arithmetic_vector_subgroup F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (arithmetic_vector_subgroup F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end w_arith.FixedDegree_1
