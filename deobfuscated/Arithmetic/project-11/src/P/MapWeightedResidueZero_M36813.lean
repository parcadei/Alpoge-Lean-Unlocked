import P.BoundInf_M43649
import P.ListProductBoundEqSum_M01451
import P.SingleOneLeOne_M02721
import P.WeightedListSumLe_M21395

noncomputable section

namespace ExplicitBounds_1.determinant_system_condition
open Ari_102 w_arith
open Ari_102.Pri_101 (BoundedLatticePairs RationalUltrascale)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

section CMFieldProperties_1

variable {α β : Type}

private theorem map_inf_4 (g : α → β) (x y : BoundedLatticePairs α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem map_sup_1 (g : α → β) (x y : BoundedLatticePairs α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem map_atom_1 (g : α → β) (a : α) : (BoundedLatticePairs.atom a).map g = BoundedLatticePairs.atom (g a) := rfl

private theorem map_combine_lattice_pairs (g : α → β) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (BoundedLatticePairs.combine_lattice_pairs x₀ l).map g = BoundedLatticePairs.combine_lattice_pairs (x₀.map g) (l.map (BoundedLatticePairs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (BoundedLatticePairs.inf (y.map g)) ih

private theorem map_fold_lattice_pairs (g : α → β) (x₀ : BoundedLatticePairs α) (l : List (BoundedLatticePairs α)) :
    (BoundedLatticePairs.fold_lattice_pairs x₀ l).map g = BoundedLatticePairs.fold_lattice_pairs (x₀.map g) (l.map (BoundedLatticePairs.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (BoundedLatticePairs.sup (y.map g)) ih

private theorem map_bind_lattice_pairs {γ : Type} (g : α → BoundedLatticePairs β) (h : β → γ) (x : BoundedLatticePairs α) :
    (x.is_homogeneous_bind_bihomogeneous g).map h = x.is_homogeneous_bind_bihomogeneous fun a => (g a).map h :=
  BoundedLatticePairs.homogeneous_bind_assoc _ _ _

end CMFieldProperties_1

section RationalUltrascale

variable {ι : Type} {dep : ι → ℕ} (s : RationalUltrascale) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem map_weighted_residue_zero (a : G.WeightedResidueData dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.WeightedResidueData dep V') := by
  unfold G.WeightedResidueData.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem ultrascale_measure_eq :
    (G.RationalUltrascale.M dep s (V := V)).map (G.WeightedResidueData.map f) = G.RationalUltrascale.M dep s (V := V') := by
  have h_le_2305 : ∀ b, (G.RationalUltrascale.generator_lattice_pairs dep s b : BoundedLatticePairs (G.WeightedResidueData dep V)).map (G.WeightedResidueData.map f) =
      G.RationalUltrascale.generator_lattice_pairs dep s b := fun b =>
    congrArg₂ BoundedLatticePairs.inf (congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl))
      (congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl))
  unfold G.RationalUltrascale.M
  generalize (Finset.univ : Finset (G.FilteredNilpotentGenerators dep)).toList = L
  cases L with
  | nil => exact congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl)
  | cons b l =>
    rw [map_combine_lattice_pairs, h_le_2305, List.map_map,
      show BoundedLatticePairs.map (G.WeightedResidueData.map f) ∘ G.RationalUltrascale.generator_lattice_pairs dep s = G.RationalUltrascale.generator_lattice_pairs dep s from funext h_le_2305]

private theorem rational_ultrascale_atlas_hypotheses :
    (G.RationalUltrascale.Pol_101 dep s (V := V)).map (G.WeightedResidueData.map f) = G.RationalUltrascale.Pol_101 dep s (V := V') := by
  unfold G.RationalUltrascale.Pol_101
  rw [map_inf_4, ultrascale_measure_eq s f hf, map_fold_lattice_pairs, List.map_map, map_atom_1,
    map_weighted_residue_zero f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg BoundedLatticePairs.atom (map_weighted_residue_zero f hf _ rfl)

private theorem residue_map_comp {W : Type} (g : W → V) (a : w_arith.SevenIndexConstraint ι W) :
    (G.RationalUltrascale.S dep s (G.map_weierstrass_point g a)).map (G.WeightedResidueData.map f) = G.RationalUltrascale.S dep s (G.map_weierstrass_point (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.map_weierstrass_point, G.RationalUltrascale.S]
    rw [map_sup_1, map_inf_4, ultrascale_measure_eq s f hf, rational_ultrascale_atlas_hypotheses s f hf, map_atom_1]
    rfl
  | c ω γ =>
    simp only [G.map_weierstrass_point, G.RationalUltrascale.S]
    rw [map_sup_1, map_inf_4, ultrascale_measure_eq s f hf, rational_ultrascale_atlas_hypotheses s f hf, map_atom_1,
      map_weighted_residue_zero f hf _ rfl]
    rfl

end RationalUltrascale

theorem residue_coordinate_lift (T : w_arith.FiniteVariableData) (s : RationalUltrascale) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : PrimeLocalAnalysis.prime_measure_space_2 p) (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ)
    (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : BoundedLatticePairs (w_arith.SevenIndexConstraint
        T.ι T.V)) :
    G.residue_weighted_subobject s ζ E σ y' x =
      ((rescale_lattice_pairs T s b x).map
        (G.WeightedResidueData.map
            fun v : residue_index_type T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.independent_residue_weight ζ E σ) := by
  unfold G.residue_weighted_subobject rescale_lattice_pairs
  rw [map_bind_lattice_pairs]
  refine congrArg (BoundedLatticePairs.eval _) (congrArg (fun F => BoundedLatticePairs.is_homogeneous_bind_bihomogeneous F x) (funext fun a => ?_))
  exact (residue_map_comp s (fun v : residue_index_type T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : residue_index_type T)) a).symm

theorem weighted_congruence_component_compatibility (T : w_arith.FiniteVariableData) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.AdmissibleHeightParameters) (hV :
        w_arith.E.AdmissibleExponentData T Q J q y e)
    (hy' : ∀ v, w_arith.E.weighted_congruence_relation q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem modular_weight_estimate : modular_weight_condition :=
  prime_residue_condition_11 prime_residue_frame_condition_holds residue_frame_extension_condition_holds residue_lattice_approximation_condition_holds rule_product_bound_eq_sum_and_constraints
    prime_residue_principle_1

private theorem AlmostSuperadditiveObservable.prime_measure_space_estimate {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AlmostSuperadditiveObservable T s m dp w ε) (h : AdmissibleScaleParameters T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p}
    (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ) (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_loc_10644 : L.independent_sum_residue_weight T (lattice_pair_list T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : BoundedLatticePairs (w_arith.SevenIndexConstraint T.ι T.V)) (h₁ : rescale_lattice_pairs T s b u ∈ lattice_pair_list T s)
    (h₂ : rescale_lattice_pairs T s b u ⊓ rescale_lattice_pairs T s b' u' ∈ lattice_pair_list T s) :
    |Con_101.rel (L.lattice_pair_element T b u) (L.lattice_pair_element T b' u') -
        Con_101.rel (G.residue_weighted_subobject s ζ E σ y' u) (G.residue_weighted_subobject s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have log_height_le_of_size_bound : ∀ x ∈ lattice_pair_list T s, (matrix_list_prod_bound x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((modular_weight_estimate T s m h).1 x hx).2.trans hw)
      hε
  rw [residue_coordinate_lift T s p W ζ σ E y' hy' b u,
    residue_coordinate_lift T s p W ζ σ E y' hy' b' u', two_mul]
  exact lattice_valuation_difference_bound _ _ _ _ _ _ ((h_loc_10644 _ h₁).trans (log_height_le_of_size_bound _ h₁)) ((h_loc_10644 _ h₂).trans (log_height_le_of_size_bound _ h₂))

theorem AlmostSuperadditiveObservable.cubic_splitting_lattice_bound {T : w_arith.FiniteVariableData} {s : RationalUltrascale} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : AlmostSuperadditiveObservable T s m dp w ε) (h : AdmissibleScaleParameters T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeLocalAnalysis.prime_measure_space_2 p)
    (ζ : number_field_zeta_condition.IndependentSum W T.n) (σ : ℝ) (E : G.NormalizedWeightCoordinates T.dep → PrimeLocalAnalysis.characteristic_locus → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h_loc_10644 : L.independent_sum_residue_weight T (lattice_pair_list T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : w_arith.WeightedFiniteSupport T.ι T.V) (hr : r ∈ T.rules) :
    |Con_101.rel (L.lattice_pair_element T true r.S) (L.lattice_pair_element T false (r.K T.o)) -
        Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |Con_101.rel (L.lattice_pair_element T true r.S) (L.lattice_pair_element T false f.P) -
          Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |Con_101.rel (L.lattice_pair_element T true r.S) (L.lattice_pair_element T true (.atom (.t r.z {f.ϖ} r.θ))) -
          Con_101.rel (G.residue_weighted_subobject s ζ E σ y' r.S) (G.residue_weighted_subobject s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (modular_weight_estimate T s m h).2.2 r hr
  have key := L.prime_measure_space_estimate h hε hw ζ σ E y' hy' h_loc_10644
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end ExplicitBounds_1.determinant_system_condition
