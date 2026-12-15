module
public import P.Bounded_M51105
public import P.ExistsCountableCompatibleExtension_M38419

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_absolute_value
open MvPolynomial w_arith.V.EffectiveForm_1

theorem map_aeval_int {A B σ : Type} [CommRing A] [CommRing B] (k : A →+* B) (x : σ → A) (p : MvPolynomial σ ℤ) :
    k (aeval x p) = aeval (k ∘ x) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem is_integral_trans {K : Type} [CommRing K] [Algebra ℚ K] {B S : Subalgebra ℚ K} (h : B ≤ S) {x : K}
    (hx : IsIntegral B x) : IsIntegral S x := by
  obtain ⟨p, hm, hp⟩ := hx
  exact ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, by rw [Polynomial.eval₂_map]; exact hp⟩

theorem integral_family_over_independent_generators {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
    {r : ℕ} {ι : Type} [Fintype ι] (y : Fin r → K) (hy : AlgebraicIndependent ℚ y) (w : ι → K)
    (hw : ∀ i, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (w i)) (t : ι → ℤ) (P : MvPolynomial (Option (Fin r)) ℚ)
    (hP : aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) P = 0)
    (hgen : ∀ Q : MvPolynomial (Option (Fin r)) ℚ,
      aeval (fun o : Option (Fin r) => o.elim (∑ i, (t i : K) * w i) y) Q = 0 → P ∣ Q)
    (y' : Fin r → L) (α : L) (hα : aeval (fun o : Option (Fin r) => o.elim α y') P = 0) :
    ∃ v : ι → L, Specialises_1 (Sum.elim y w) (Sum.elim y' v) ∧ ∑ i, (t i : L) * v i = α := by
  classical
  set u : K := ∑ i, (t i : K) * w i with h_arg_6372
  let psi_cast_add : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] K := aeval fun o => o.elim u y
  let chart_zero : MvPolynomial (Option (Fin r)) ℚ →ₐ[ℚ] L := aeval fun o => o.elim α y'
  have exists_det_difference_representation : ∀ p, psi_cast_add p = 0 → chart_zero p = 0 := fun p hp => by
    obtain ⟨q, rfl⟩ := hgen p hp
    rw [map_mul, show chart_zero P = 0 from hα, zero_mul]
  let S0 : Subalgebra ℚ K := psi_cast_add.range
  let f : MvPolynomial (Option (Fin r)) ℚ →+* S0 := psi_cast_add.rangeRestrict.toRingHom
  have hf : Function.Surjective f := psi_cast_add.rangeRestrict_surjective
  let h_cont_100 : S0 →+* L := RingHom.liftOfSurjective f hf ⟨chart_zero.toRingHom, fun p hp =>
    RingHom.mem_ker.mpr (exists_det_difference_representation p (by simpa [f] using congrArg Subtype.val (RingHom.mem_ker.mp hp)))⟩
  have h_loc_9316 : ∀ p, h_cont_100 (f p) = chart_zero p := fun p => RingHom.liftOfSurjective_comp_apply f hf _ p
  let S1 : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (Sum.elim y w))
  have h_mem_2151 : ∀ k, y k ∈ S0 := fun k => ⟨X (some k), by simp [psi_cast_add]⟩
  have h_mem_28 : u ∈ S1 := Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩)
  have h_le_3001 : S0 ≤ S1 := by
    rintro _ ⟨p, rfl⟩
    change psi_cast_add p ∈ S1
    induction p using MvPolynomial.induction_on with
    | C a => simpa [psi_cast_add] using S1.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S1.add_mem hp hq
    | mul_X p o hp =>
      rw [map_mul]
      refine S1.mul_mem hp ?_
      cases o with
      | none => rw [show psi_cast_add (X none) = u by simp [psi_cast_add]]; exact h_mem_28
      | some k => rw [show psi_cast_add (X (some k)) = y k by simp [psi_cast_add]]; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
  letI : Algebra S0 S1 := (Subalgebra.inclusion h_le_3001).toRingHom.toAlgebra
  let χ : S1 →ₐ[S0] K := { toRingHom := S1.val.toRingHom, commutes' := fun _ => rfl }
  have h_le_1075 : Algebra.adjoin ℚ (Set.range y) ≤ S0 := Algebra.adjoin_le (by rintro _ ⟨k, rfl⟩; exact h_mem_2151 k)
  have h_integrable_48 : ∀ s : S1, IsIntegral S0 (s : K) := by
    have hle : S1 ≤ (integralClosure S0 K).restrictScalars ℚ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
      cases j with
      | inl k => exact isIntegral_algebraMap (R := S0) (A := K) (x := ⟨y k, h_mem_2151 k⟩)
      | inr i => exact is_integral_trans h_le_1075 (hw i)
    intro s
    have := hle s.2
    rwa [Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at this
  obtain ⟨ψ, hψ, -⟩ := integral_specialization.exists_countable_compatible_extension (R := S0) (S := S1) (F := K) (L := L) Subtype.val_injective χ 1
    one_ne_zero (fun s => ⟨0, by rw [pow_zero, one_smul]; exact h_integrable_48 s⟩) h_cont_100 (by rw [map_one]; exact one_ne_zero)
  have h_loc_68 : ∀ s : S0, ψ (Subalgebra.inclusion h_le_3001 s) = h_cont_100 s := fun s => RingHom.congr_fun hψ s
  let exists_finite_bihomogeneous_relations : Fin r ⊕ ι → S1 := fun j => ⟨Sum.elim y w j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let v : ι → L := fun i => ψ (exists_finite_bihomogeneous_relations (Sum.inr i))
  have hgy : ∀ k, ψ (exists_finite_bihomogeneous_relations (Sum.inl k)) = y' k := fun k => by
    have : exists_finite_bihomogeneous_relations (Sum.inl k) = Subalgebra.inclusion h_le_3001 (f (X (some k))) := Subtype.ext (by simp [exists_finite_bihomogeneous_relations, f, psi_cast_add])
    rw [this, h_loc_68, h_loc_9316]
    simp [chart_zero]
  have hgu : ψ ⟨u, h_mem_28⟩ = α := by
    have : (⟨u, h_mem_28⟩ : S1) = Subalgebra.inclusion h_le_3001 (f (X none)) := Subtype.ext (by simp [f, psi_cast_add])
    rw [this, h_loc_68, h_loc_9316]
    simp [chart_zero]
  have hcomp : ψ ∘ exists_finite_bihomogeneous_relations = Sum.elim y' v := by
    funext j
    cases j with
    | inl k => exact hgy k
    | inr i => rfl
  refine ⟨v, fun F hF => ?_, ?_⟩
  · have h1 : ((aeval exists_finite_bihomogeneous_relations F : S1) : K) = 0 := by
      rw [← hF]
      exact map_aeval_int S1.val.toRingHom exists_finite_bihomogeneous_relations F
    have h0 : aeval exists_finite_bihomogeneous_relations F = 0 := Subtype.ext h1
    calc aeval (Sum.elim y' v) F = aeval (ψ ∘ exists_finite_bihomogeneous_relations) F := by rw [hcomp]
      _ = ψ (aeval exists_finite_bihomogeneous_relations F) := (map_aeval_int ψ exists_finite_bihomogeneous_relations F).symm
      _ = 0 := by rw [h0, map_zero]
  · have hsum : (∑ i, (t i : S1) * exists_finite_bihomogeneous_relations (Sum.inr i)) = ⟨u, h_mem_28⟩ := Subtype.ext (by simp [exists_finite_bihomogeneous_relations, u])
    calc ∑ i, (t i : L) * v i = ψ (∑ i, (t i : S1) * exists_finite_bihomogeneous_relations (Sum.inr i)) := by simp [v, map_sum]
      _ = α := by rw [hsum, hgu]

end Corollaries_1.LogCotangent_1.has_absolute_value
