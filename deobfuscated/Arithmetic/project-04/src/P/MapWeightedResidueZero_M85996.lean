import P.FiniteListCondition_M08194

noncomputable section
namespace w_arith.E.PrimeListAlgorithms
open Ari_102
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)

section CMFieldProperties_1
variable {α β : Type}

theorem map_inf_4 (g : α → β) (x y : BoundedLatticePairs α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

theorem map_sup_1 (g : α → β) (x y : BoundedLatticePairs α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

theorem map_atom_1 (g : α → β) (a : α) : (BoundedLatticePairs.atom a).map g = BoundedLatticePairs.atom (g a) := rfl

theorem map_combine_lattice_pairs (g : α → β) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (BoundedLatticePairs.combine_lattice_pairs x₀ l).map g = BoundedLatticePairs.combine_lattice_pairs (x₀.map g) (l.map (BoundedLatticePairs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (BoundedLatticePairs.inf (y.map g)) ih

theorem map_fold_lattice_pairs (g : α → β) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (BoundedLatticePairs.fold_lattice_pairs x₀ l).map g = BoundedLatticePairs.fold_lattice_pairs (x₀.map g) (l.map (BoundedLatticePairs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (BoundedLatticePairs.sup (y.map g)) ih

theorem map_bind_lattice_pairs {γ : Type} (g : α → BoundedLatticePairs β) (h : β → γ) (x : BoundedLatticePairs α) :
    (x.is_homogeneous_bind_bihomogeneous g).map h = x.is_homogeneous_bind_bihomogeneous fun a => (g a).map h :=
  BoundedLatticePairs.homogeneous_bind_assoc _ _ _
end CMFieldProperties_1

section RationalUltrascale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : RationalUltrascale) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf

theorem map_weighted_residue_zero (a : G.WeightedResidueData dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.WeightedResidueData dep V') := by
  unfold G.WeightedResidueData.map
  rw [ha, hf]

theorem ultrascale_measure_eq : (G.RationalUltrascale.M dep s (V := V)).map (G.WeightedResidueData.map f) = G.RationalUltrascale.M dep s (V := V') := by
  have h_le_2305 : ∀ b, (G.RationalUltrascale.generator_lattice_pairs dep s b : BoundedLatticePairs (G.WeightedResidueData dep V)).map (G.WeightedResidueData.map f) = G.RationalUltrascale.generator_lattice_pairs dep s b := fun b =>
    congrArg₂ BoundedLatticePairs.inf (congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl))
      (congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl))
  unfold G.RationalUltrascale.M
  generalize (Finset.univ : Finset (G.FilteredNilpotentGenerators dep)).toList = L
  cases L with
  | nil => exact congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl)
  | cons b l =>
    rw [map_combine_lattice_pairs, h_le_2305, List.map_map, show (BoundedLatticePairs.map (G.WeightedResidueData.map f) ∘ G.RationalUltrascale.generator_lattice_pairs dep s) = G.RationalUltrascale.generator_lattice_pairs dep s from
      funext h_le_2305]

theorem rational_ultrascale_atlas_hypotheses : (G.RationalUltrascale.Pol_101 dep s (V := V)).map (G.WeightedResidueData.map f) = G.RationalUltrascale.Pol_101 dep s (V := V') := by
  unfold G.RationalUltrascale.Pol_101
  rw [map_inf_4, ultrascale_measure_eq s f hf, map_fold_lattice_pairs, List.map_map, map_atom_1, map_weighted_residue_zero f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl)

theorem residue_map_comp {W : Type} (g : W → V) (a : w_arith.SevenIndexConstraint ι W) :
    (G.RationalUltrascale.S dep s (G.map_weierstrass_point g a)).map (G.WeightedResidueData.map f) = G.RationalUltrascale.S dep s (G.map_weierstrass_point (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.map_weierstrass_point, G.RationalUltrascale.S]
    rw [map_sup_1, map_inf_4, ultrascale_measure_eq s f hf, rational_ultrascale_atlas_hypotheses s f hf, map_atom_1]
    rfl
  | c ω γ =>
    simp only [G.map_weierstrass_point, G.RationalUltrascale.S]
    rw [map_sup_1, map_inf_4, ultrascale_measure_eq s f hf, rational_ultrascale_atlas_hypotheses s f hf, map_atom_1, map_weighted_residue_zero f hf _ rfl]
    rfl
end RationalUltrascale

theorem list_membership_condition_holds : list_membership_condition := by
  intro T s p _ _ W ζ σ E y' h0 b x
  have hf : (fun v : WittCoordinateLift T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) 0 = 0 := funext h0
  unfold G.residue_weighted_subobject up
  rw [map_bind_lattice_pairs]
  refine congrArg (BoundedLatticePairs.eval _) (congrArg (fun F => BoundedLatticePairs.is_homogeneous_bind_bihomogeneous F x) (funext fun a => ?_))
  exact (residue_map_comp s (fun v : WittCoordinateLift T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n))) hf
    (fun v => ((v, b) : WittCoordinateLift T)) a).symm

theorem weighted_congruence_component_compatibility : finite_list_uniform_bound := by
  intro T Q J q y e p y' h_le_1248 hV hR l
  have hy : y T.o l = 0 := by rw [hV.zero]; rfl
  have he : e T.o l = 0 := by rw [hV.small T.o h_le_1248.zero]; rfl
  have h := hR T.o l
  rw [hy, he, pow_zero, one_mul] at h
  have h' : ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = ((0 : ℤ) : ZMod (p ^ T.n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by rw [Nat.cast_pow]; exact h)
  rw [h', Int.cast_zero]

end w_arith.E.PrimeListAlgorithms
