import P.WittWeightMatrix_M64578

open Filter Topology
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1
open Ari_102 Ari_102.Pri_101

namespace lattice_eval_val_eq_of_step_comparison

variable {α L : Type} [CompleteValuedLattice L]

theorem lattice_hom_map_eval (Θ : LatticeHom L L) (s : α → L) (x : BoundedLatticePairs α) :
    Θ (x.eval s) = x.eval fun a => Θ (s a) := by
  induction x with
  | atom a => simp [BoundedLatticePairs.eval]
  | sup x y hx hy => simp [BoundedLatticePairs.eval, hx, hy]
  | inf x y hx hy => simp [BoundedLatticePairs.eval, hx, hy]

theorem eval_mono_of_box {s t : α → L} (x : BoundedLatticePairs α) (h : x.box_parametrization_principle fun a => s a ≤ t a) : x.eval s ≤ x.eval t := by
  induction x with
  | atom a => simpa [BoundedLatticePairs.eval, BoundedLatticePairs.box_parametrization_principle] using h
  | sup x y hx hy =>
    simp only [BoundedLatticePairs.box_parametrization_principle] at h
    simpa [BoundedLatticePairs.eval] using sup_le_sup (hx h.1) (hy h.2)
  | inf x y hx hy =>
    simp only [BoundedLatticePairs.box_parametrization_principle] at h
    simpa [BoundedLatticePairs.eval] using inf_le_inf (hx h.1) (hy h.2)

theorem box_mono_1 {p q : α → Prop} (x : BoundedLatticePairs α) (h : x.box_parametrization_principle p) (hpq : ∀ a, p a → q a) : x.box_parametrization_principle q := by
  induction x with
  | atom a => simpa [BoundedLatticePairs.box_parametrization_principle] using hpq a (by simpa [BoundedLatticePairs.box_parametrization_principle] using h)
  | sup x y hx hy =>
    simp only [BoundedLatticePairs.box_parametrization_principle] at h ⊢
    exact ⟨hx h.1, hy h.2⟩
  | inf x y hx hy =>
    simp only [BoundedLatticePairs.box_parametrization_principle] at h ⊢
    exact ⟨hx h.1, hy h.2⟩

end lattice_eval_val_eq_of_step_comparison

open lattice_eval_val_eq_of_step_comparison in
theorem prime_residue_of_modular_condition (h : tendsto_step_eval_valuation) : lattice_eval_val_eq_of_step_comparison := by
  intro α L _ x f g b hΘ
  have key : ∀ (f g : α → Mri_100 L), (∀ ε > 0, Con_101.val (x.eval fun a => (g a).step (b a)) ≤
      Con_101.val (x.eval fun a => (f a).step (b a - ε))) →
      Con_101.val (x.eval fun a => (g a).step (b a)) ≤ Con_101.val (x.eval fun a => (f a).step (b a)) :=
    fun f g hfg => ge_of_tendsto (h x f b) (eventually_of_mem self_mem_nhdsWithin hfg)
  refine le_antisymm (key g f fun ε hε => ?_) (key f g fun ε hε => ?_)
  · obtain ⟨Θ, com_102, szp_100⟩ := hΘ ε hε
    have hle : (x.eval fun a => Θ ((f a).step (b a))) ≤ x.eval fun a => (g a).step (b a - ε) :=
      eval_mono_of_box x (box_mono_1 x szp_100 fun a ha => (ha (b a)).1)
    rw [← com_102, lattice_hom_map_eval]
    exact Con_101.strict.monotone hle
  · obtain ⟨Θ, com_102, szp_100⟩ := hΘ ε hε
    have hle : (x.eval fun a => (g a).step (b a)) ≤ Θ (x.eval fun a => (f a).step (b a - ε)) := by
      rw [lattice_hom_map_eval]
      exact eval_mono_of_box x (box_mono_1 x szp_100 fun a ha => (ha (b a)).2)
    exact (Con_101.strict.monotone hle).trans_eq (com_102 _)

end w_arith.AllDegreesForm_1.CMFieldProperties_1
