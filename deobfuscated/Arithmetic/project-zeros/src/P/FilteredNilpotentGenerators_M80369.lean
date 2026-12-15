module

public import P.FinitePlaceSumPermLe_M41889
public import P.PadicCoefficientPrecompEquiv_M65327
public import P.NegMulErrorBound_M48366
public import P.PadicApproximationEstimate_M31082
public import P.ConstantSquareCornerBounds_M88703
public import P.BoundedCoordinateFamilyEstimate_M20407
public import P.ExistsUniformWeightPowerBound_M38826
public import P.FinsetSumMem_M44888
public import P.SumCharacterMap_M52599
public import P.FinsetSumCharacterCongr_M81169

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlocks

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

abbrev finite_residue_type : Type := (Unit × Fin 2) ⊕ Empty

def e₂ : endpoint_order_condition Unit Empty finite_residue_type := Equiv.refl _

section Blocks

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
  [DecidableEq h_arg_11590] (e : endpoint_order_condition Pl h_arg_11590 σ)

def inj (π : Pl) (α : finite_residue_type) : σ :=
  e (Sum.elim (fun p : Unit × Fin 2 => (Sum.inl (π, p.2) : (Pl × Fin 2) ⊕ h_arg_11590)) (fun x : Empty => x.elim) α)

abbrev Alg_100 (Q : σ → ℕ) (π : Pl) : finite_residue_type → ℕ := fun α => Q (inj e π α)

theorem modulus_inj (Q : σ → ℕ) (a : ℕ) (π : Pl) (α : finite_residue_type) :
    e.skew_adjoint_of_hermitian_contraction a Q (inj e π α) = e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π) α := by
  rcases α with ⟨u, i⟩ | x
  · simp [endpoint_order_condition.skew_adjoint_of_hermitian_contraction, inj, e₂, Alg_100]
  · exact x.elim

instance auxiliary_box_modulus_ne_zero (Q : σ → ℕ) (a : ℕ) [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] (π : Pl) (α : finite_residue_type) :
    NeZero (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π) α) :=
  ⟨by rw [← modulus_inj]; exact NeZero.ne _⟩

def FilteredNilpotentGenerators (Q : σ → ℕ) : Pl ⊕ h_arg_11590 → Type :=
  Sum.elim (fun π => Box (Alg_100 e Q π)) (fun i => ZMod (Q (e (Sum.inr i))))

def place_indexed_type (a : ℕ) (Q : σ → ℕ) : Pl ⊕ h_arg_11590 → Type :=
  Sum.elim (fun π => Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) (fun i => ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i))))

instance fintype_residue_fiber (Q : σ → ℕ) [∀ α, NeZero (Q α)] : ∀ β, Fintype (FilteredNilpotentGenerators e Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

instance fintype_auxiliary_residue_fiber (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] : ∀ β, Fintype (place_indexed_type e a Q β)
  | .inl _ => inferInstanceAs (Fintype (Box _))
  | .inr _ => inferInstanceAs (Fintype (ZMod _))

def rel_index_bound_and_finite_cover (Q : σ → ℕ) (X : Box Q) : ∀ β, FilteredNilpotentGenerators e Q β
  | .inl π => fun α => X (inj e π α)
  | .inr i => X (e (Sum.inr i))

def generator_box (Q : σ → ℕ) (Z : ∀ β, FilteredNilpotentGenerators e Q β) : Box Q := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (Alg_100 e Q π)) (.inl ((), i))).val : ZMod (Q α))
  | .inr i => ((Z (.inr i) : ZMod (Q (e (Sum.inr i)))).val : ZMod (Q α))

def box_fiber_equiv (Q : σ → ℕ) [∀ α, NeZero (Q α)] : Box Q ≃ ∀ β, FilteredNilpotentGenerators e Q β where
  toFun := rel_index_bound_and_finite_cover e Q
  invFun := generator_box e Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [generator_box, rel_index_bound_and_finite_cover, inj, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
    · simp only [generator_box, rel_index_bound_and_finite_cover, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · simp only [generator_box, rel_index_bound_and_finite_cover, inj, Sum.elim_inl, Equiv.symm_apply_apply]
        exact ZMod.natCast_zmod_val (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (Q (e (Sum.inl (π, i)))))
      · exact x.elim
    · simp only [generator_box, rel_index_bound_and_finite_cover, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (Q (e (Sum.inr i))))

theorem val_cast_of_modulus_eq {n m : ℕ} (h : n = m) (x : ZMod n) : ((x.val : ZMod m)).val = x.val := by
  subst h
  rw [ZMod.val_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨hn.ne'⟩
    exact Nat.mod_eq_of_lt (ZMod.val_lt x)

def split_box_coordinates (a : ℕ) (Q : σ → ℕ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) : ∀ β, place_indexed_type e a Q β
  | .inl π => fun α => ((X' (inj e π α)).val : ZMod (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π) α))
  | .inr i => X' (e (Sum.inr i))

def residue_tuple_to_box (a : ℕ) (Q : σ → ℕ) (Z : ∀ β, place_indexed_type e a Q β) : Box (e.skew_adjoint_of_hermitian_contraction a Q) := fun α =>
  match e.symm α with
  | .inl (π, i) => (((Z (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) (.inl ((), i))).val : ZMod (e.skew_adjoint_of_hermitian_contraction a Q α))
  | .inr i => ((Z (.inr i) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i)))).val : ZMod (e.skew_adjoint_of_hermitian_contraction a Q α))

def shifted_box_fiber_equiv (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)] : Box (e.skew_adjoint_of_hermitian_contraction a Q) ≃ ∀ β, place_indexed_type e a Q β where
  toFun := split_box_coordinates e a Q
  invFun := residue_tuple_to_box e a Q
  left_inv := by
    intro X
    funext α
    obtain ⟨p, rfl⟩ := e.surjective α
    rcases p with ⟨π, i⟩ | i
    · simp only [residue_tuple_to_box, split_box_coordinates, Equiv.symm_apply_apply]
      rw [val_cast_of_modulus_eq (modulus_inj e Q a π (Sum.inl ((), i)))]
      exact ZMod.natCast_zmod_val _
    · simp only [residue_tuple_to_box, split_box_coordinates, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val _
  right_inv := by
    intro Z
    funext β
    rcases β with π | i
    · funext α
      rcases α with ⟨⟨⟩, i⟩ | x
      · have h := val_cast_of_modulus_eq (modulus_inj e Q a π (Sum.inl ((), i))).symm
          (Z (Sum.inl π) (Sum.inl ((), i)) : ZMod (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π) (Sum.inl ((), i))))
        show ((residue_tuple_to_box e a Q Z (e (Sum.inl (π, i)))).val : ZMod (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π) (Sum.inl ((), i)))) = _
        simp only [residue_tuple_to_box, Equiv.symm_apply_apply]
        erw [h]
        exact ZMod.natCast_zmod_val _
      · exact x.elim
    · simp only [residue_tuple_to_box, split_box_coordinates, Equiv.symm_apply_apply]
      exact ZMod.natCast_zmod_val (Z (Sum.inr i) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i))))

theorem auxiliary_size_bounds_reindex {Q : σ → ℕ} {a : ℕ} (ha : e.AuxiliarySizeBounds a Q) (π : Pl) : e₂.AuxiliarySizeBounds a (Alg_100 e Q π) := by
  exact ⟨ha.1, fun _ => ha.2 π⟩

theorem box_estimate_inl (Q : σ → ℕ) (v : ℤ) (X : Box Q) (π : Pl) :
    rel_index_bound_and_finite_cover e Q (e.finite_polynomial_system_estimate v X) (.inl π) = e₂.finite_polynomial_system_estimate v (rel_index_bound_and_finite_cover e Q X (.inl π) : Box (Alg_100 e Q π)) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.translate_box v X (e (Sum.inl (π, i))) = e₂.translate_box v (rel_index_bound_and_finite_cover e Q X (Sum.inl π)) (Sum.inl ((), i))
    simp only [endpoint_order_condition.translate_box, Equiv.symm_apply_apply, e₂, Equiv.refl_symm, Equiv.refl_apply]
    rfl
  · exact x.elim

theorem box_estimate_inr (Q : σ → ℕ) (v : ℤ) (X : Box Q) (i : h_arg_11590) :
    rel_index_bound_and_finite_cover e Q (e.finite_polynomial_system_estimate v X) (.inr i) = rel_index_bound_and_finite_cover e Q X (.inr i) := by
  show e.translate_box v X (e (Sum.inr i)) = X (e (Sum.inr i))
  simp only [endpoint_order_condition.translate_box, Equiv.symm_apply_apply]

theorem val_injected_coordinate (a : ℕ) (Q : σ → ℕ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (π : Pl) (α : finite_residue_type) :
    ((split_box_coordinates e a Q X' (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) α).val = (X' (inj e π α)).val :=
  val_cast_of_modulus_eq (modulus_inj e Q a π α) _

theorem box_place_index_eq (a : ℕ) (Q : σ → ℕ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (π : Pl) :
    e₂.box_place_index a (split_box_coordinates e a Q X' (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) () = e.box_place_index a X' π := by
  unfold endpoint_order_condition.box_place_index
  rw [val_injected_coordinate, val_injected_coordinate]
  rfl

theorem box_place_weight_eq_eval (a : ℕ) (Q : σ → ℕ) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (π : Pl) :
    e₂.box_place_weight a wi (split_box_coordinates e a Q X' (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) () = e.box_place_weight a wi X' π := by
  unfold endpoint_order_condition.box_place_weight
  rw [box_place_index_eq, val_injected_coordinate, val_injected_coordinate]
  rfl

theorem box_reindex_equiv_1 (Q : σ → ℕ) [∀ α, NeZero (Q α)] (a : ℕ) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (π : Pl) :
    rel_index_bound_and_finite_cover e Q (e.ex a wi X') (.inl π) = e₂.ex a wi (split_box_coordinates e a Q X' (.inl π) : Box (e₂.skew_adjoint_of_hermitian_contraction a (Alg_100 e Q π))) := by
  funext α
  rcases α with ⟨⟨⟩, i⟩ | x
  · show e.ex a wi X' (e (Sum.inl (π, i))) = e₂.ex a wi (split_box_coordinates e a Q X' (Sum.inl π)) (Sum.inl ((), i))
    have hs : e₂.symm (Sum.inl ((), i)) = Sum.inl ((), i) := rfl
    simp only [endpoint_order_condition.ex, Equiv.symm_apply_apply, hs]
    rw [box_place_weight_eq_eval, box_place_index_eq]
    rfl
  · exact x.elim

theorem residue_coordinate_inr (Q : σ → ℕ) (a : ℕ) (wi : ℤ) (X' : Box (e.skew_adjoint_of_hermitian_contraction a Q)) (i : h_arg_11590) :
    rel_index_bound_and_finite_cover e Q (e.ex a wi X') (.inr i) =
      (((split_box_coordinates e a Q X' (.inr i) : ZMod (e.skew_adjoint_of_hermitian_contraction a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
  show e.ex a wi X' (e (Sum.inr i)) = _
  simp only [endpoint_order_condition.ex, Equiv.symm_apply_apply]
  rfl

end Blocks

end ExtendedRiemannHypothesis_1.ModularBlocks
