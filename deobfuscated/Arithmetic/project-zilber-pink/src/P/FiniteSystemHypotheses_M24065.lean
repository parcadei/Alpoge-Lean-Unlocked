module
public import P.BasisCoordinatesMod_M45971
public import P.UniformizationOfEncodingBounds_M64431

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ResidueSums Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def observable_pair_condition [NeZero m] (f : O → ZMod m) (τ : ℝ) (E : σ → characteristic_locus → ZMod m) (V : σ → characteristic_locus → O) : Prop :=
  siegel_uniformization_1 (fun o α => E α o) ∧ ∀ α, thi_100 (fun o => E α o ≠ f (V α o)) ≤ τ

namespace ResidueSets_1

theorem observable_of_factorization {Γ Δ : Type} {Y : characteristic_locus → Δ} {Z : characteristic_locus → Γ} (f : Γ → Δ) (h : ∀ ω, Y ω = f (Z ω)) :
    observable_relation Y Z :=
  fun ω ω' hz => by rw [h ω, h ω', hz]

abbrev FiniteSystemHypotheses (D : Type) (j₀ : D) (n : ℕ) : Type := {j // j ≠ j₀} → ZMod n

def split (j₀ : D) (n : ℕ) : mem_of_coordinate_extension D n ≃ ZMod n × FiniteSystemHypotheses D j₀ n where
  toFun x := (x j₀, fun j => x j.1)
  invFun p j := if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.2]

def pi_prod_equiv_1 {Γ Δ Λ : σ → Type} (e : ∀ α, Γ α × Δ α ≃ Λ α) :
    ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Λ α) where
  toFun p α := e α (p.1 α, p.2 α)
  invFun y := (fun α => ((e α).symm (y α)).1, fun α => ((e α).symm (y α)).2)
  left_inv p := by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_) <;> simp
  right_inv y := by
    funext α
    simp

def finite_system_residue (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) {n : ℕ} (r : FiniteSystemHypotheses D j₀ n) : ZMod m :=
  ρ (∑ j : {j // j ≠ j₀}, ((r j).val : ℤ) • b j.1)

def assemble_system_coordinate (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × FiniteSystemHypotheses D j₀ n)) : mem_of_coordinate_extension D n :=
  (split j₀ n).symm ((((u⁻¹ * (p.1 - finite_system_residue b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) : ℕ) : ZMod n), p.2.2)

theorem residue_add_mul_lt_1 [NeZero m] {n : ℕ} (a : ZMod m) (k : Fin (n / m)) : a.val + m * (k : ℕ) < n := by
  have h1 : a.val < m := ZMod.val_lt a
  have h2 : (k : ℕ) + 1 ≤ n / m := k.2
  calc a.val + m * (k : ℕ) < m + m * (k : ℕ) := by omega
    _ = m * ((k : ℕ) + 1) := by ring
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

theorem residue_digit_val [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × FiniteSystemHypotheses D j₀ n)) :
    (assemble_system_coordinate b ρ j₀ u n p j₀).val = (u⁻¹ * (p.1 - finite_system_residue b ρ j₀ p.2.2) : ZMod m).val + m * (p.2.1 : ℕ) := by
  simp only [assemble_system_coordinate, split, Equiv.coe_fn_symm_mk, dite_true]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (residue_add_mul_lt_1 _ _)]

theorem residue_param_other_coord (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ)
    (p : ZMod m × (Fin (n / m) × FiniteSystemHypotheses D j₀ n)) (j : {j // j ≠ j₀}) : assemble_system_coordinate b ρ j₀ u n p j.1 = p.2.2 j := by
  simp [assemble_system_coordinate, split, j.2]

theorem modular_embedding_injective [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (n : ℕ) : Function.Injective (assemble_system_coordinate b ρ j₀ u n) := by
  rintro ⟨e, k, r⟩ ⟨e', k', r'⟩ h
  have hr : r = r' := funext fun j => by
    have h1 := residue_param_other_coord b ρ j₀ u n (e, k, r) j
    have h2 := residue_param_other_coord b ρ j₀ u n (e', k', r') j
    rw [h] at h1
    exact h1.symm.trans h2
  subst hr
  have wed_100 := congrArg (fun x : mem_of_coordinate_extension D n => (x j₀).val) h
  simp only [residue_digit_val] at wed_100
  set a := (u⁻¹ * (e - finite_system_residue b ρ j₀ r) : ZMod m)
  set a' := (u⁻¹ * (e' - finite_system_residue b ρ j₀ r) : ZMod m)
  have hm : 0 < m := NeZero.pos m
  have ha : a.val = a'.val := by
    have := congrArg (· % m) wed_100
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at this
    exact this
  have hk : (k : ℕ) = k' := by
    have := congrArg (· / m) wed_100
    simp only [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at this
    exact this
  have ha' : a = a' := ZMod.val_injective m ha
  have he : e = e' := by
    have := congrArg (fun x => (u : ZMod m) * x) ha'
    simp only [a, a', ← mul_assoc, Units.mul_inv, one_mul] at this
    exact sub_left_injective this
  rw [he, Fin.ext hk]

theorem projected_basis_lift_eq [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ)
    (hu : ρ (b j₀) = u) (n : ℕ) (p : ZMod m × (Fin (n / m) × FiniteSystemHypotheses D j₀ n)) :
    ρ (exists_uniform_adjoint_residual_bound b (assemble_system_coordinate b ρ j₀ u n p)) = p.1 := by
  have hs : ∑ j : {j // j ≠ j₀}, (((assemble_system_coordinate b ρ j₀ u n p) j.1).val : ℤ) • b j.1 =
      ∑ j : {j // j ≠ j₀}, ((p.2.2 j).val : ℤ) • b j.1 :=
    Finset.sum_congr rfl fun j _ => by rw [residue_param_other_coord]
  unfold exists_uniform_adjoint_residual_bound
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, hs, map_add, residue_digit_val, map_zsmul, hu, zsmul_eq_mul]
  change _ + finite_system_residue b ρ j₀ p.2.2 = _
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val, mul_comm, ← mul_assoc, Units.mul_inv,
    one_mul, sub_add_cancel]

theorem reconstruct_of_coordinate_eq [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) {n : ℕ}
    [NeZero n] (x : mem_of_coordinate_extension D n) (a : ZMod m) (k : Fin (n / m))
    (h : ((x j₀).val : ℤ) = (a.val : ℤ) + (m : ℤ) * ((k : ℕ) : ℤ)) :
    x = assemble_system_coordinate b ρ j₀ u n ((u : ZMod m) * a + finite_system_residue b ρ j₀ (fun j => x j.1), k, fun j => x j.1) := by
  have h' : (x j₀).val = a.val + m * (k : ℕ) := by exact_mod_cast h
  apply (split j₀ n).injective
  refine Prod.ext ?_ (funext fun j => ?_)
  · simp only [assemble_system_coordinate, Equiv.apply_symm_apply, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    change x j₀ = _
    rw [← h', ZMod.natCast_zmod_val]
  · simp only [assemble_system_coordinate, Equiv.apply_symm_apply]
    rfl

def coordinate_triple_equiv (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (u : (ZMod m)ˣ) (n : ℕ) :
    (ZMod m × Fin (n / m)) × FiniteSystemHypotheses D j₀ n ≃ ZMod m × (Fin (n / m) × FiniteSystemHypotheses D j₀ n) where
  toFun p := ((u : ZMod m) * p.1.1 + finite_system_residue b ρ j₀ p.2, (p.1.2, p.2))
  invFun y := (((u⁻¹ : (ZMod m)ˣ) * (y.1 - finite_system_residue b ρ j₀ y.2.2), y.2.1), y.2.2)
  left_inv p := by
    obtain ⟨⟨a, k⟩, r⟩ := p
    simp [← mul_assoc]
  right_inv y := by
    obtain ⟨e, k, r⟩ := y
    simp [← mul_assoc]

end ResidueSets_1

open ResidueSets_1 in
theorem uniform_basis_residue [NeZero m] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → characteristic_locus → mem_of_coordinate_extension D (q α)}
    (hX : siegel_uniformization_1 fun o α => X α o) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (Θ : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (E : σ → characteristic_locus → ZMod m) (Q : (α : σ) → characteristic_locus → Θ α) (dec : (α : σ) → ZMod m × Θ α → mem_of_coordinate_extension D (q α)),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α e θ, ρ (exists_uniform_adjoint_residual_bound b (dec α (e, θ))) = e) ∧
        siegel_uniformization_1 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, thi_100 (fun o => X α o ≠ dec α (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  obtain ⟨j₀, degree_budget⟩ := hρ
  set u := degree_budget.unit
  have hu : ρ (b j₀) = (u : ZMod m) := degree_budget.unit_spec.symm
  let φ := (pi_prod_equiv_1 fun α => (split j₀ (q α)).symm).symm
  let AnalyticGeometry : characteristic_locus → ((α : σ) → mem_of_coordinate_extension D (q α)) := fun o α => X α o
  let h_loc_21696 : characteristic_locus → ((α : σ) → ZMod (q α)) := fun o α => X α o j₀
  let RingOperationFiltration : characteristic_locus → ((α : σ) → FiniteSystemHypotheses D j₀ (q α)) := fun o α j => X α o j.1
  have hφ : ∀ o, φ (AnalyticGeometry o) = (h_loc_21696 o, RingOperationFiltration o) := fun o => rfl
  have h_loc_7251 : siegel_uniformization_1 (exi_114 h_loc_21696 RingOperationFiltration) := siegel_uniformization_comp_equiv hX φ
  obtain ⟨h_le_1487, h_loc_10601, h_loc_14141⟩ := uniform_pair_iff.1 h_loc_7251
  have h_loc_17388 : Indep (exi_114 h_loc_21696 RingOperationFiltration) Z :=
    hXZ.mono (observable_of_factorization (fun x => φ x) fun o => (hφ o).symm) (random_variable_relation_refl Z)
  have h1 : Indep Z (exi_114 RingOperationFiltration h_loc_21696) :=
    (h_loc_17388.mono (observable_of_factorization (fun p => (p.2, p.1)) fun _ => rfl) (random_variable_relation_refl Z)).symm
  have h_loc_20123 : Indep h_loc_21696 (exi_114 Z RingOperationFiltration) := (Indep.indep_pair_reassoc h1 h_loc_14141.symm).1.symm
  have h_le_3826 : Loc (exi_114 Z RingOperationFiltration) := loc_map_two int_109 h_loc_10601.1 Prod.mk
  obtain ⟨E', Q', h_le_784, hind, hpr⟩ := uniformization_of_indep_local h_le_1487 h_le_3826 h_loc_20123 hm
  let ideal_rank_condition : characteristic_locus → ((α : σ) → ZMod m × Fin (q α / m)) := fun o α => (E' α o, Q' α o)
  let T : characteristic_locus → ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m) × ((α : σ) → Fin (q α / m)) :=
    fun o => ((fun α => h_loc_21696 o α), (fun α => E' α o), (fun α => Q' α o))
  have h_loc_18044 : Indep ideal_rank_condition RingOperationFiltration :=
    hind.mono (observable_of_factorization (fun t α => (t.2.1 α, t.2.2 α)) fun _ => rfl) (coordinate_pair_relation Z RingOperationFiltration)
  have h_loc_6068 : siegel_uniformization_1 (exi_114 ideal_rank_condition RingOperationFiltration) := uniform_pair_iff.2 ⟨h_le_784, h_loc_10601, h_loc_18044⟩
  have hTR : Indep (exi_114 T RingOperationFiltration) Z := by
    have h2 : Indep T (exi_114 RingOperationFiltration Z) :=
      hind.mono (random_variable_relation_refl T) (observable_of_factorization (fun p => (p.2, p.1)) fun _ => rfl)
    have h3 : Indep RingOperationFiltration Z :=
      hXZ.mono (observable_of_factorization (fun x α j => x α j.1) fun _ => rfl) (random_variable_relation_refl Z)
    exact (Indep.indep_pair_reassoc h2 h3).1
  let ψ := pi_prod_equiv_1 fun α => coordinate_triple_equiv b ρ j₀ u (q α)
  refine ⟨fun α => Fin (q α / m) × FiniteSystemHypotheses D j₀ (q α), fun α => inferInstance, fun α => inferInstance,
    fun α => ⟨(⟨0, Nat.div_pos (hm α) (NeZero.pos m)⟩, 0)⟩,
    fun α o => (u : ZMod m) * E' α o + finite_system_residue b ρ j₀ (RingOperationFiltration o α), fun α o => (Q' α o, RingOperationFiltration o α),
    fun α => assemble_system_coordinate b ρ j₀ u (q α), fun α => modular_embedding_injective b ρ j₀ u (q α),
    fun α e θ => projected_basis_lift_eq b ρ j₀ u hu (q α) (e, θ), ?_, ?_, fun α => ?_⟩
  · exact siegel_uniformization_comp_equiv h_loc_6068 ψ
  · refine hTR.mono (observable_of_factorization (fun p => (φ.symm (p.1.1, p.2),
      fun α => (u : ZMod m) * p.1.2.1 α + finite_system_residue b ρ j₀ (p.2 α), fun α => (p.1.2.2 α, p.2 α))) fun o => ?_)
      (random_variable_relation_refl Z)
    refine Prod.ext ?_ rfl
    exact (φ.symm_apply_apply (AnalyticGeometry o)).symm
  · refine le_trans (event_functional_mono fun o eva_108 => ?_) (hpr α)
    intro hB
    exact eva_108 (reconstruct_of_coordinate_eq b ρ j₀ u (X α o) (E' α o) (Q' α o) hB)

end com_125.Field
