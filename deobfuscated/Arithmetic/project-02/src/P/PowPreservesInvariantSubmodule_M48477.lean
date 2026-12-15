import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

private theorem pow_preserves_invariant_submodule {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {B : Submodule k V} (hB : ∀ v ∈ B, φ v ∈ B) (N : ℕ) :
    ∀ v ∈ B, (φ ^ N) v ∈ B := by
  induction N with
  | zero => exact fun v wed_100 => by simpa using wed_100
  | succ N ih =>
    intro v wed_100
    rw [pow_succ', Module.End.mul_apply]
    exact hB _ (ih v wed_100)

private theorem trace_of_invariant_subspaces {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {A B : Submodule k V} [FiniteDimensional k A] (hBA : B ≤ A)
    (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B) (hAB : ∀ v ∈ A, φ v ∈ B) :
    LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  have : FiniteDimensional k B := Submodule.finiteDimensional_of_le hBA
  have hf : ∀ x : A, φ.restrict hA x ∈ B.comap A.subtype := fun x => hAB x x.2
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ (φ.restrict hA) hf,
    ← LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe hBA)]
  congr 1

private theorem linear_restriction_of_pow_mem {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (φ : V →ₗ[k] V) (N : ℕ) :
    ∀ {A B : Submodule k V} [FiniteDimensional k A], B ≤ A →
      ∀ (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B), (∀ v ∈ A, (φ ^ N) v ∈ B) →
      LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  induction N with
  | zero =>
    intro A B _ hBA hA hB hAB
    have hAB' : A = B := le_antisymm (fun v wed_100 => by simpa using hAB v wed_100) hBA
    subst hAB'
    rfl
  | succ N ih =>
    intro A B _ hBA hA hB hAB
    let C : Submodule k V := B ⊔ A.map φ
    have hCA : C ≤ A := sup_le hBA (by
      rintro _ ⟨v, wed_100, rfl⟩
      exact hA v wed_100)
    have hBC : B ≤ C := le_sup_left
    have hC : ∀ v ∈ C, φ v ∈ C := fun v wed_100 => Submodule.mem_sup_right ⟨v, hCA wed_100, rfl⟩
    have hAC : ∀ v ∈ A, φ v ∈ C := fun v wed_100 => Submodule.mem_sup_right ⟨v, wed_100, rfl⟩
    have : FiniteDimensional k C := Submodule.finiteDimensional_of_le hCA
    have hCB : ∀ v ∈ C, (φ ^ N) v ∈ B := by
      intro v wed_100
      obtain ⟨b, hb, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp wed_100
      rw [map_add]
      refine B.add_mem (pow_preserves_invariant_submodule φ hB N b hb) ?_
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hAB a ha
    rw [ih hBC hC hB hCB, trace_of_invariant_subspaces φ hCA hA hC hAC]

theorem submodule_dimension_principle : core_hypothesis_1 := by
  intro k V _ _ _ φ W n h hW hn
  have hR : ∀ m, ∀ v ∈ LinearMap.range (φ ^ m), φ v ∈ LinearMap.range (φ ^ m) := by
    rintro m _ ⟨y, rfl⟩
    exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
  have h_loc_13004 : LinearMap.range (φ ^ n) ≤ W := by
    rintro _ ⟨y, rfl⟩
    exact hn y
  have hfin : endomorphism_condition_1 φ := ⟨n, Submodule.finiteDimensional_of_le h_loc_13004⟩
  refine ⟨hfin, ?_⟩
  simp only [endomorphism_scalar, hfin, ↓reduceDIte]
  have : FiniteDimensional k (LinearMap.range (φ ^ Nat.find hfin)) := Nat.find_spec hfin
  have hB : ∀ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin),
      φ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v wed_100 => ⟨h v wed_100.1, hR _ v wed_100.2⟩
  have h_loc_2730 : ∀ v ∈ LinearMap.range (φ ^ Nat.find hfin),
      (φ ^ n) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨hn _, (φ ^ n) y, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]
  have h_loc_4403 : ∀ v ∈ W, (φ ^ Nat.find hfin) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v wed_100 => ⟨pow_preserves_invariant_submodule φ h _ v wed_100, v, rfl⟩
  rw [← linear_restriction_of_pow_mem φ n inf_le_right (hR _) hB h_loc_2730,
    linear_restriction_of_pow_mem φ _ inf_le_left h hB h_loc_4403]

end w_arith.IntermediateFieldIndependence_2
