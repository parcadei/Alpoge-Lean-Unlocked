module
public import P.PairedIntegralsEqDiagonal_M63206

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100

open Ari_102 com_125.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : Fin_101.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

theorem smul_eq_zero_of_map_top_eq_bot (N : Fin_101.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) {a : O} (ha : a ∈ 𝔓)
    (x : N.W) : a • x = 0 := by
  have hx : (fun _ : Unit => a • x) ∈ ((⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a)).1 := by
    refine Submodule.mem_map.2 ⟨fun _ => x, Submodule.mem_top, ?_⟩
    funext k
    simp [binary_map_apply_eq_sum]
  rw [h a ha] at hx
  change _ ∈ (⊥ : Submodule O (Unit → N.W)) at hx
  exact congrFun ((Submodule.mem_bot O).1 hx) ()

theorem exists_quotient_order_equiv (N : Fin_101.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) :
    ∃ N' : Fin_101.{0} (O ⧸ 𝔓), Nonempty (Fin_101.Sub_100 N N') := by
  have hT : Module.IsTorsionBySet O N.W (𝔓 : Set O) := fun x a => smul_eq_zero_of_map_top_eq_bot N h a.2 x
  letI : Module (O ⧸ 𝔓) N.W := hT.module
  haveI : IsScalarTower O (O ⧸ 𝔓) N.W := ⟨fun a s x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change (a * b) • x = a • (b • x)
    exact mul_smul a b x⟩
  haveI : SMulCommClass (O ⧸ 𝔓) O N.W := ⟨fun s a x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change b • (a • x) = a • (b • x)
    exact smul_comm b a x⟩
  have h_loc_20176 : ∀ s : O ⧸ 𝔓, N.toint_102.is_compatible_endomorphism (DistribSMul.toLinearMap O N.W s) := by
    intro s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    have e : DistribSMul.toLinearMap O N.W (Ideal.Quotient.mk 𝔓 b) =
        algebraMap O (Module.End O N.W) b := by
      ext x
      rw [Module.algebraMap_end_apply, ← Ideal.Quotient.algebraMap_eq]
      exact algebraMap_smul (O ⧸ 𝔓) b x
    rw [e]
    exact int_102.compatible_algebra_map (M := N.toint_102) b
  have hact : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι O) (y : ι → N.W),
      arithmeticAction_1 N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = arithmeticAction_1 N.W t y := by
    intro ι κ _ t y
    funext k
    simp only [binary_map_apply_eq_sum, Matrix.map_apply, algebraMap_smul]
  let up : ∀ {ι : Type}, Submodule O (ι → N.W) → Submodule (O ⧸ 𝔓) (ι → N.W) := fun A =>
    { carrier := A
      add_mem' := A.add_mem
      zero_mem' := A.zero_mem
      smul_mem' := fun s x hx => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        exact A.smul_mem b hx }
  have hres : ∀ {ι : Type} (A : Submodule O (ι → N.W)), (up A).restrictScalars O = A :=
    fun A => Submodule.ext fun _ => Iff.rfl
  let e : ∀ (ι : Type) [Fintype ι], N.Sub ι ≃o (Fin_101.extended_rank_measure N h_loc_20176).Sub ι := fun ι _ =>
    { toFun := fun A => ⟨up A.1, by change (up A.1).restrictScalars O ∈ N.D ι; rw [hres]; exact A.2⟩
      invFun := fun B => Fin_101.underlying_subspace N h_loc_20176 B
      left_inv := fun A => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      right_inv := fun B => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      map_rel_iff' := ⟨fun hle _ hx => hle hx, fun hle _ hx => hle hx⟩ }
  refine ⟨Fin_101.extended_rank_measure N h_loc_20176, ⟨{ app := e, app_preserves_bound := ?_, map_polynomial_action := ?_, matrix_identity_2 := ?_ }⟩⟩
  · intro ι _ A
    have h1 : Fin_101.underlying_subspace N h_loc_20176 (e ι A) = A := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
    change (N.rel (Fin_101.underlying_subspace N h_loc_20176 (e ι A)) (Fin_101.underlying_subspace N h_loc_20176 ⊥)).toReal = (N.rel A ⊥).toReal
    rw [h1]
    exact congrArg (fun X => (N.rel A X).toReal) (Subtype.ext (Submodule.ext fun _ => Iff.rfl))
  · intro ι κ _ _ t A
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ A.1.map (arithmeticAction_1 N.W t) ↔ x ∈ (up A.1).map (arithmeticAction_1 N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change (∃ y, y ∈ A.1 ∧ arithmeticAction_1 N.W t y = x) ↔
      ∃ y, y ∈ A.1 ∧ arithmeticAction_1 N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = x
    simp only [hact]
  · intro ι κ _ _ t B
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ B.1.comap (arithmeticAction_1 N.W t) ↔ x ∈ (up B.1).comap (arithmeticAction_1 N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change arithmeticAction_1 N.W t x ∈ B.1 ↔ arithmeticAction_1 N.W (t.map (algebraMap O (O ⧸ 𝔓))) x ∈ up B.1
    exact Iff.of_eq (congrArg (fun y => y ∈ B.1) (hact t x).symm)

theorem PrimeIdealRankExtension.map_coefficients_of_algebra_compatibility {B : PrimeIdealModel 𝔽 O M P 𝔓} (l : PrimeIdealRankExtension B) :
    ∀ a ∈ 𝔓, (⊤ : l.N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥ := by
  intro a ha
  have hrange : ∀ X : l.N.Sub Unit, l.above X ∈ B.T.C Unit ∧ PrimeModularArithmetic_1.low B.T Unit ≤ l.above X ∧
      l.above X ≤ B.T.o.pow Unit := fun X => (l.range (l.above X)).1 ⟨X, rfl⟩
  have hbot : l.above (⊥ : l.N.Sub Unit) = PrimeModularArithmetic_1.low B.T Unit := by
    obtain ⟨X₀, h_le_5730⟩ := (l.range (PrimeModularArithmetic_1.low B.T Unit)).2
      ⟨PrimeModularArithmetic_1.lie_commutator_criterion, le_rfl, PrimeModularArithmetic_1.mul_lower_le_error⟩
    refine le_antisymm ?_ (hrange ⊥).2.1
    rw [← h_le_5730]
    exact l.above.monotone bot_le
  apply l.above.injective
  rw [hbot, l.map]
  refine sup_eq_right.2 ?_
  by_cases h0 : a = 0
  · subst h0
    have hz : ((B.iso Unit).symm (l.above ⊤)).map (Matrix.of fun _ _ : Unit => (0 : O)) = ⊥ := by
      refine Subtype.ext ?_
      change Submodule.map (arithmeticAction_1 _ (0 : Matrix Unit Unit O)) _ = ⊥
      rw [arithmetic_action_zero, Submodule.map_zero]
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [hz, (B.iso Unit).map_bot]
    exact bot_le
  · have ht : (Matrix.of fun _ _ : Unit => a) = a • (1 : Matrix Unit Unit O) := by
      ext ⟨⟩ ⟨⟩
      simp
    have com_102 : 1 ≤ B.val a := (B.sub_residue_mem_next a h0 1).1 (by simpa using ha)
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [ht, B.scalar a h0 _ (hrange ⊤).1]
    calc B.T.exists_uniform_valuation_bound_of_is_algebraic (B.val a : ℝ) (l.above ⊤) ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic 1 (l.above ⊤) :=
          Closed_1.span_power_bound_antitone_1 (by exact_mod_cast com_102) (hrange ⊤).1
      _ ≤ B.T.exists_uniform_valuation_bound_of_is_algebraic 1 (B.T.o.pow Unit) :=
          (Closed_1.transform_le_transform_iff 1 (hrange ⊤).1 Closed_1.origin_mem_unit_cone_1).2 (hrange ⊤).2.2

end ExtendedRiemannHypothesis_1.Sub_100
