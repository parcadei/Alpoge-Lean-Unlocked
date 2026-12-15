import P.ModelLiftingPrinciples_M45104
import P.PlaneInterpolationBound_M03148

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1 (FixedPairDecomposition)
open ArithmeticProducts (alg_hom_eq_of_separable_pow QuadraticAlgebraPresentation shift)

private theorem value_shift (pl : ResidueMetricCompatibility) {R : Type} [CommRing R] {g : ℕ} {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing)
    {p : ℕ → R} (hp : DifferentialGenericPoint C p) (k : ℕ) (a : Fin k → R) :
    value_1 p (shift C k a) = p k + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C k a = ((⟨C.f k, mem k⟩ + ∑ j, a j • ⟨C.f j, mem j⟩ : C.ring) : R⸨X⸩) := by
    rw [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum]
    simp only [ArithmeticProducts.coe_smul_1, shift]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp only [hχ, hf]

private theorem is_root_of_character_eval {A : Type} [CommRing A] [Algebra ℂ A] {k d : ℕ} (u : GaloisEquivariantPlaneData k d) (φ f : A)
    (χ : A →ₐ[ℂ] ℂ) (h : alg_hom_eq_of_separable_pow u.1 φ f = 0) : (u.F (χ φ)).IsRoot (χ f) := by
  have h' := congrArg χ h
  simp only [alg_hom_eq_of_separable_pow, map_add, map_sub, map_sum, map_smul, map_mul, map_pow, map_zero, smul_eq_mul] at h'
  simp only [GaloisEquivariantPlaneData.F, IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul, mul_assoc]
  exact h'

theorem meromorphic_polynomial_continuation : pole_order_bound_1 := by
  intro e exists_common_period_mod_ideal g n k d P S G M a a' hk hg hd hM h_loc_576 ha ha'
  classical
  let C : P → FixedPairDecomposition ℂ g := fun p => (M p).toFixedPairDecomposition
  obtain ⟨w, hw₁, hw₂, h_mem_1693, hw⟩ := e.differential_extension_1 g k d P S G C a a' hk hg hd (fun p => ⟨(hM p).1.1, (hM p).2⟩)
    (fun j l => h_loc_576 (Sum.inl (j, l))) ha ha'
  let T : Fin n → P → ℂ := fun i p => value_1 ((M p).val i) (shift (C p) k (a p))
  let Y : Fin n → P → ℂ := fun i p => value_1 ((M p).val i) (shift (C p) (k + 1) (a' p))
  have com_102 : ∀ i l, (fun p => (M p).val i l) ∈ S := fun i l => h_loc_576 (Sum.inr (i, l))
  have hT : ∀ i, T i ∈ S := fun i => by
    have : T i = fun p => (M p).val i k + ∑ j, a p j * (M p).val i j := funext fun p =>
      value_shift e.points (hM p).1.1 ((hM p).1.2 i) k (a p)
    rw [this]
    have hs : (∑ j : Fin k, (fun p => a p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha j) (com_102 i j)
    convert S.add_mem (com_102 i k) hs using 1
    funext p
    simp [Finset.sum_apply]
  have hY : ∀ i, Y i ∈ S := fun i => by
    have : Y i = fun p => (M p).val i (k + 1) + ∑ j, a' p j * (M p).val i j := funext fun p =>
      value_shift e.points (hM p).1.1 ((hM p).1.2 i) (k + 1) (a' p)
    rw [this]
    have hs : (∑ j : Fin (k + 1), (fun p => a' p j) * fun p => (M p).val i j) ∈ S :=
      S.sum_mem fun j _ => S.mul_mem (ha' j) (com_102 i j)
    convert S.add_mem (com_102 i (k + 1)) hs using 1
    funext p
    simp [Finset.sum_apply]
  let u : P → analytic_family_type k d n := fun p => (w p, fun i => (T i p, Y i p))
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ : P => ℂ) p).comp S.val.toRingHom
  obtain ⟨Θ, hΘ⟩ := exists_common_period_mod_ideal k hk
  let τ : Fin n → S := fun i => MvPolynomial.aeval
    (fun o : Option (PairedCoordinateIndices k) => o.elim (⟨T i, hT i⟩ : S) fun q => (⟨fun p => (w p).1 q, hw₁ q⟩ : S)) Θ
  have hτ : ∀ i p, (τ i).1 p = MvPolynomial.aeval (fun o : Option (PairedCoordinateIndices k) => o.elim (T i p) (w p).1) Θ := by
    intro i p
    change ev p (τ i) = _
    dsimp only [τ]
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext o
    cases o <;> rfl
  let θ : S := ⟨_, h_mem_1693⟩ * ((∏ i, τ i) * ∏ q ∈ Finset.univ.offDiag, ((⟨T q.1, hT q.1⟩ : S) - ⟨T q.2, hT q.2⟩))
  have hθ : ∀ p, θ.1 p = (monic_of_monic_specializations (w p).2).discr * ((∏ i, (τ i).1 p) * ∏ q ∈ Finset.univ.offDiag, (T q.1 p - T q.2 p)) := by
    intro p
    change ev p θ = _
    simp only [θ, map_mul, map_prod, map_sub]
    rfl
  refine ⟨u, θ, τ, hw₁, hw₂, fun i => ⟨hT i, hY i⟩, fun p => ?_⟩
  have h_loc_5678 : (C p).theta_value_entry_nonvanishing := (hM p).1.1
  obtain ⟨φ, hφ, -⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le h_loc_5678 hg (a p)
  obtain ⟨f, hf, -⟩ := e.bounded_height_interpolation.exists_subset_shift_of_norm_le h_loc_5678 (hg.trans k.le_succ) (a' p)
  have mat_106 : QuadraticAlgebraPresentation φ f (w p) := (hw p φ f hφ hf (w p)).2 rfl
  have scaled_root_bound : ∀ i, ((w p).F (T i p)).IsRoot (Y i p) := fun i => by
    obtain ⟨⟨χ, hχ⟩, -⟩ := (e.points ℂ g (C p) h_loc_5678).2 _ ((hM p).1.2 i)
    have h := is_root_of_character_eval (w p) φ f χ mat_106.2.2.1
    rwa [hχ, hχ, hφ, hf] at h
  have hlo_168 : (w p).Num_100 ↔ (monic_of_monic_specializations (w p).2).Separable :=
    ⟨fun h => h.2, (e.intermediate_field_differential_condition_2 (C p).ring g k d φ f (w p) (e.field_differential_condition.1 g (C p) h_loc_5678) hk mat_106).2.1⟩
  have hsep : ∀ i, (τ i).1 p ≠ 0 ↔ ((w p).F (T i p)).Separable := fun i => by
    rw [hτ]
    exact hΘ d (w p) (T i p)
  refine ⟨fun v => ⟨fun wed_100 => ?_, fun wed_100 => ?_⟩, ?_, fun i => ⟨scaled_root_bound i, hsep i⟩⟩
  · obtain ⟨hv₁, hv₂⟩ := wed_100
    refine Prod.ext ((hw p φ f hφ hf v.1).1 (hv₁ φ f hφ hf)) (funext fun i => ?_)
    exact hv₂ i
  · subst wed_100
    exact ⟨fun φ' f' hφ' hf' => (hw p φ' f' hφ' hf' (w p)).2 rfl, fun i => rfl⟩
  · rw [hθ, mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff,
      ← ArithmeticProducts.separable_iff_discr_ne_zero, ← hlo_168]
    simp only [analytic_family_type.Num_100, u, GaloisEquivariantPlaneData.has_100, Set.mem_univ, true_and, Finset.mem_univ, forall_const,
      Finset.mem_offDiag, sub_ne_zero, hsep]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => ⟨h₂ i, scaled_root_bound i⟩, fun i j hij => by_contra fun h => h₃ (i, j) h hij⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, fun i => (h₂ i).1, fun q hq h => hq (h₃ h)⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
