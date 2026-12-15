import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.Ab
open Filter Topology Matrix

theorem exists_separating_dot_product {ι : Type} [Fintype ι] {x z : Option ι → ℂ} (x1 : x none = 1) (map_zeta_ratio_inv_action : z none = 1) :
    ∃ c, c ⬝ᵥ x ≠ 0 ∧ (x ≠ z → c ⬝ᵥ z = 0) := by
  classical
  by_cases e : x = z
  · exact ⟨Pi.single none 1, by simp [x1], fun m => (m e).elim⟩
  · obtain ⟨o, e⟩ := Function.ne_iff.1 e
    exact ⟨Pi.single o 1 - Pi.single none (z o), by simp [x1, sub_ne_zero.2 e], fun _ => by simp [map_zeta_ratio_inv_action]⟩
theorem sum_prod_dot_product {B T ι : Type} [Fintype B] [Fintype T] [DecidableEq T] [Fintype ι] (c : T → ι → ℂ) (x : B → ι → ℂ) :
    ∑ β, ∏ t, c t ⬝ᵥ x β = ∑ w : T → ι, (∏ t, c t (w t)) * ∑ β, ∏ t, x β (w t) := by
  simp only [dotProduct, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Finset.mul_sum]
  exact Finset.sum_comm
theorem exists_eq_of_mixed_moments {B ι : Type} [Fintype B] [Fintype ι] (a b : B → Option ι → ℂ) (a1 : ∀ β, a β none = 1) (evr_100 : ∀ β, b β none = 1)
    (h : ∀ w : B ⊕ B → Option ι, ∑ β, ∏ t, a β (w t) = ∑ β, ∏ t, b β (w t)) (β₀ : B) : ∃ γ, a β₀ = b γ := by
  classical
  by_contra n
  choose c c1 c2 using fun t : B ⊕ B => exists_separating_dot_product (z := Sum.elim a b t) (a1 β₀) (by cases t <;> simp [a1, evr_100])
  have z : ∑ β, ∏ t, c t ⬝ᵥ a β = 0 := ((sum_prod_dot_product c a).trans ((Finset.sum_congr rfl fun w _ => congrArg _ (h w)).trans
    (sum_prod_dot_product c b).symm)).trans (Finset.sum_eq_zero fun β _ => Finset.prod_eq_zero (Finset.mem_univ (.inr β))
      (c2 (.inr β) fun e => n ⟨β, e⟩))
  have e : ∀ β, ∏ t, c t ⬝ᵥ a β = (if a β₀ = a β then 1 else 0 : ℕ) * ∏ t, c t ⬝ᵥ a β₀ := fun β => by
    split_ifs with e
    · rw [e, Nat.cast_one, one_mul]
    · rw [Nat.cast_zero, zero_mul]; exact Finset.prod_eq_zero (Finset.mem_univ (.inl β)) (c2 (.inl β) e)
  rw [Finset.sum_congr rfl fun β _ => e β, ← Finset.sum_mul, ← Nat.cast_sum] at z
  have := Finset.sum_eq_zero_iff.1 (Nat.cast_eq_zero.1 ((mul_eq_zero.1 z).resolve_right
    (Finset.prod_ne_zero_iff.2 fun t _ => c1 t))) β₀ (Finset.mem_univ _)
  rw [if_pos rfl] at this
  exact one_ne_zero this

variable {A Y : Type} [TopologicalSpace A] (S : Set A) (PairedRepresentationBounds : A → (A → Y) → Prop)
def SplitInvariantFrame : Type := {e : Σ x : S, Germ (𝓝[S] x.1) Y // ∃ g, PairedRepresentationBounds e.1 g ∧ ↑g = e.2}
variable {S PairedRepresentationBounds}
def SplitInvariantFrame.mk (x : S) (g : A → Y) (h : PairedRepresentationBounds x g) : SplitInvariantFrame S PairedRepresentationBounds := ⟨⟨x, ↑g⟩, g, h, rfl⟩
instance : TopologicalSpace (SplitInvariantFrame S PairedRepresentationBounds) where
  IsOpen W := ∀ x g h, SplitInvariantFrame.mk x g h ∈ W → ∀ᶠ z : S in 𝓝 x, ∀ h', SplitInvariantFrame.mk z g h' ∈ W
  isOpen_univ _ _ _ _ := .of_forall fun _ _ => trivial
  isOpen_inter _ _ a b x g h m := ((a x g h m.1).and (b x g h m.2)).mono fun _ e h' => ⟨e.1 h', e.2 h'⟩
  isOpen_sUnion _ a x g h := fun ⟨W, m, e⟩ => (a W m x g h e).mono fun _ e h' => ⟨W, m, e h'⟩
theorem eval_aeval_sum_option (x : S) {p : A → Prop} : (∀ᶠ z in 𝓝[S] x.1, p z) ↔ ∀ᶠ z : S in 𝓝 x, p z := by
  rw [← map_nhds_subtype_val, eventually_map]
theorem SplitInvariantFrame.frobenius_descent_of_stable (g : A → Y) : IsOpen {e : SplitInvariantFrame S PairedRepresentationBounds | ↑g = e.1.2} := fun x _ _ m =>
  ((eval_aeval_sum_option x).1 (eventually_eventually_nhdsWithin.2 (Germ.coe_eq.1 m))).mono fun _ e _ => Germ.coe_eq.2 e
theorem SplitInvariantFrame.matrix_reduction_of_auxiliary_bounds : Continuous fun e : SplitInvariantFrame S PairedRepresentationBounds => e.1.1 := ⟨fun _ o _ _ _ m => (o.eventually_mem m).mono fun _ e _ => e⟩

theorem mono {B : Type} [Nonempty B] [SimplyConnectedSpace S] [LocallyPathConnectedSpace S]
    (cg : ∀ x ∈ S, ∀ g g', PairedRepresentationBounds x g → g =ᶠ[𝓝[S] x] g' → PairedRepresentationBounds x g')
    (lc : ∀ x₀ ∈ S, ∃ g : B → A → Y, ∀ᶠ x in 𝓝[S] x₀, (∀ b, PairedRepresentationBounds x (g b)) ∧ ∀ h, PairedRepresentationBounds x h → ∃! b, g b =ᶠ[𝓝[S] x] h)
    {x₀ : A} (h₀ : x₀ ∈ S) {g₀ : A → Y} (a : PairedRepresentationBounds x₀ g₀) : ∃ g, g₀ =ᶠ[𝓝[S] x₀] g ∧ ∀ x ∈ S, PairedRepresentationBounds x g := by
  classical
  have local_orbit_comparison : IsCoveringMap fun e : SplitInvariantFrame S PairedRepresentationBounds => e.1.1 := fun x => by
    obtain ⟨g, h⟩ := lc x x.2
    obtain ⟨V, h, o, m⟩ := eventually_nhds_iff.1 ((eval_aeval_sum_option x).1 h)
    let : TopologicalSpace B := ⊥
    have : DiscreteTopology B := ⟨rfl⟩
    have : Nonempty (S → SplitInvariantFrame S PairedRepresentationBounds) := ⟨fun _ => .mk ⟨x₀, h₀⟩ g₀ a⟩
    refine (IsEvenlyCovered.of_trivialization (t := IsOpen.trivializationDiscrete (f := fun e : SplitInvariantFrame S PairedRepresentationBounds => e.1.1)
      (fun b => {e | e.1.1 ∈ V ∧ ↑(g b) = e.1.2}) V o ?_ ?_ ?_ ?_ ?_) m).to_isEvenlyCovered_preimage
    · exact fun b W s => ⟨fun w => (w.preimage SplitInvariantFrame.matrix_reduction_of_auxiliary_bounds).inter ((o.preimage SplitInvariantFrame.matrix_reduction_of_auxiliary_bounds).inter (SplitInvariantFrame.frobenius_descent_of_stable _)), fun w =>
        isOpen_iff_mem_nhds.2 fun z e => ((w z (g b) ((h z (s e)).1 b) ⟨e, s e, rfl⟩).and (o.eventually_mem (s e))).mono
          fun u e => (e.1 ((h u e.2).1 b)).1⟩
    · rintro b ⟨⟨z, u⟩, p⟩ ⟨-, e⟩ ⟨⟨z', u'⟩, p'⟩ ⟨-, e'⟩ (rfl : z = z')
      exact Subtype.ext (congrArg (Sigma.mk z) (Eq.trans (Eq.symm e) e'))
    · exact fun b z e => ⟨.mk z (g b) ((h z e).1 b), ⟨e, rfl⟩, rfl⟩
    · exact fun b b' n => Set.disjoint_left.2 fun e p p' => n (((h _ p.1).2 _ ((h _ p.1).1 b')).unique
        (Germ.coe_eq.1 (p.2.trans p'.2.symm)) EventuallyEq.rfl)
    · intro z e
      obtain ⟨u, p, r⟩ := z.2
      obtain ⟨b, q, -⟩ := (h _ e).2 u p
      exact Set.mem_iUnion.2 ⟨b, e, (Germ.coe_eq.2 q).trans r⟩
  obtain ⟨F, ⟨pair_eq_code_of_equality, f1⟩, -⟩ := local_orbit_comparison.existsUnique_continuousMap_lifts (.id S) ⟨x₀, h₀⟩ (.mk ⟨x₀, h₀⟩ g₀ a) rfl
  have f1 : ∀ x, (F x).1.1 = x := congrFun f1
  choose u u1 mem_subfield_of_algebraic_sequence using fun x => (F x).2
  have key : ∀ (x : S) (g : A → Y), ↑g = (F x).1.2 → g =ᶠ[𝓝[S] x.1] fun z => if h : z ∈ S then u ⟨z, h⟩ z else g₀ z := fun x g e =>
    (eval_aeval_sum_option x).2 ((((SplitInvariantFrame.frobenius_descent_of_stable g).preimage F.continuous).eventually_mem e).mono fun z e => by
      have := (Germ.coe_eq.1 (Eq.trans e (mem_subfield_of_algebraic_sequence z).symm)).self_of_nhdsWithin (F z).1.1.2
      rw [f1] at this
      exact this.trans (dif_pos (t := fun h => u ⟨z, h⟩ z) z.2).symm)
  exact ⟨_, key ⟨x₀, h₀⟩ g₀ (by rw [pair_eq_code_of_equality]; rfl), fun x m => cg x m _ _ ((congrArg (fun z : S => PairedRepresentationBounds z (u ⟨x, m⟩)) (f1 _)).mp (u1 _))
    (key ⟨x, m⟩ _ (mem_subfield_of_algebraic_sequence _))⟩

end finite_scale_index.analytic_matrix_data.Ab
