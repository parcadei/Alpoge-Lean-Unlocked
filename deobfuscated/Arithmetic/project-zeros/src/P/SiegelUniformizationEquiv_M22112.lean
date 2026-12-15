module
public import P.ExistsResidueSpecialization_M80458

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisMeasure.GaloisNumberFields_2

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem siegel_uniformization_equiv {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X) (e : Γ ≃ Δ) :
    siegel_uniformization_1 fun o => e (X o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hX
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (X o) = c) = fun o => X o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem adjoint_lift_apply {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (x : mem_of_coordinate_extension D q)
    (j : D) : b.repr (com_125.Field.exists_uniform_adjoint_residual_bound b x) j = ((x j).val : ℤ) := by
  rw [com_125.Field.exists_uniform_adjoint_residual_bound, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem adjoint_lift_mod {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) {q : ℕ} (M : ℕ)
    (x : mem_of_coordinate_extension D q) : basis_coordinates_mod b M (com_125.Field.exists_uniform_adjoint_residual_bound b x) = fun j => ((x j).val : ZMod M) := by
  funext j
  simp only [basis_coordinates_mod, adjoint_lift_apply b, Int.cast_natCast]

theorem zmod_pair_cast_injective {N Q : ℕ} [NeZero (N * Q)] (h_loc_1709 : N.Coprime Q) :
    Function.Injective fun x : ZMod (N * Q) => (((x.val : ZMod Q)), ((x.val : ZMod N))) := by
  intro x y hxy
  simp only [Prod.mk.injEq] at hxy
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff] at hxy
  have h : x.val ≡ y.val [MOD N * Q] := (Nat.modEq_and_modEq_iff_modEq_mul h_loc_1709).1 ⟨hxy.2, hxy.1⟩
  apply ZMod.val_injective
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h

theorem coprime_prime_power_lift (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] {q' : ℕ} [NeZero q']
    (SiegelGeometryCoreHypotheses : ι → characteristic_locus → mem_of_coordinate_extension E.w.D q') (hU : siegel_uniformization_1 fun o b => SiegelGeometryCoreHypotheses b o) (r N : ℕ) [NeZero N]
    (hq : q' = N * E.P ^ r) (hN : N.Coprime E.P) :
    siegel_uniformization_1 fun o => ((fun b => E.exists_residue_specialization r (SiegelGeometryCoreHypotheses b) o), fun b => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) N (E.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)) := by
  subst hq
  have h_loc_1709 : N.Coprime (E.P ^ r) := Nat.Coprime.pow_right r hN
  let f : (ι → mem_of_coordinate_extension E.w.D (N * E.P ^ r)) → (ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D N) :=
    fun x => (fun b j => ((x b j).val : ZMod (E.P ^ r)), fun b j => ((x b j).val : ZMod N))
  have hinj : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq] at hxy
    funext b j
    exact zmod_pair_cast_injective h_loc_1709 (Prod.ext (congrFun (congrFun hxy.1 b) j) (congrFun (congrFun hxy.2 b) j))
  have hcard : Fintype.card (ι → mem_of_coordinate_extension E.w.D (N * E.P ^ r)) =
      Fintype.card ((ι → mem_of_coordinate_extension E.w.D (E.P ^ r)) × (ι → mem_of_coordinate_extension E.w.D N)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    rw [← mul_pow, ← mul_pow, mul_comm (E.P ^ r) N]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h := siegel_uniformization_equiv hU e
  convert h using 2 with o
  simp only [e, Equiv.ofBijective_apply, f, BlowupSequenceOpenCover.exists_residue_specialization, adjoint_lift_mod]
