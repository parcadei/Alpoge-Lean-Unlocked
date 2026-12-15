import P.EquivariantCoordinateAlgebra_M95339

namespace PairedCoreHypotheses.card_common_zeros_le_of_not_dvd

open NumberField IntermediateField int_106
section
variable (k : Type) [Field k] [NumberField k] [Algebra k Alg_100]

theorem exists_galois_extension_of_solution : IsGalois k Alg_100 := by
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k Alg_100 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k Alg_100

instance : SMulCommClass (Alg_100 ≃ₐ[k] Alg_100) (𝓞 k) (𝓞 Alg_100) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k Alg_100 a * x) = algebraMap k Alg_100 a * g x
  rw [map_mul, g.commutes])⟩

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 Alg_100) (Alg_100 ≃ₐ[k] Alg_100) := ⟨fun x hx => by
  have := exists_galois_extension_of_solution k
  have h1 : (x : Alg_100) ∈ (⊥ : IntermediateField k Alg_100) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k Alg_100).toIntAlgHom (algebraMap k Alg_100).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k Alg_100 q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_disjoint_reindexing (P Q : Ideal (𝓞 Alg_100)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : Alg_100 ≃ₐ[k] Alg_100, ∀ x : 𝓞 Alg_100, x ∈ Q ↔ g • x ∈ P := by
  have := exists_galois_extension_of_solution k
  have := invariant k
  let _ : TopologicalSpace (𝓞 Alg_100) := ⊥
  have : DiscreteTopology (𝓞 Alg_100) := ⟨rfl⟩
  have : ContinuousSMul (Alg_100 ≃ₐ[k] Alg_100) (𝓞 Alg_100) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : Alg_100) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Alg_100 ≃ₐ[k] Alg_100) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : Alg_100 →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : Alg_100 →+* PadicAlgCl p} {e' : Alg_100 →+* PadicAlgCl p'}
end PairedCoreHypotheses.card_common_zeros_le_of_not_dvd
