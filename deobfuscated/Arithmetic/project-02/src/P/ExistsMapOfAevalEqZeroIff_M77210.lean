import P.WittCoordinateLift_M05499

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

namespace abs_value_restriction

variable {F E : Type} [Field F] [Field E] [Algebra F base_field] [Algebra E base_field]

def pull (h : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) : E := Classical.choose (h (up a) ⟨a, rfl⟩)

lemma embedding_pull_eq (h : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) :
    algebraMap E base_field (pull h a) = algebraMap F base_field a :=
  Classical.choose_spec (h (up a) ⟨a, rfl⟩)

def exists_map_of_aeval_eq_zero_iff (h : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) : F →+* E where
  toFun := pull h
  map_one' := (algebraMap E base_field).injective (by rw [embedding_pull_eq, map_one, map_one])
  map_mul' a b := (algebraMap E base_field).injective <| by
    rw [embedding_pull_eq, map_mul, map_mul, embedding_pull_eq, embedding_pull_eq]
  map_zero' := (algebraMap E base_field).injective (by rw [embedding_pull_eq, map_zero, map_zero])
  map_add' a b := (algebraMap E base_field).injective <| by
    rw [embedding_pull_eq, map_add, map_add, embedding_pull_eq, embedding_pull_eq]

lemma map_initial_term (h : GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E) (a : F) : algebraMap E base_field (exists_map_of_aeval_eq_zero_iff h a) = algebraMap F base_field a :=
  embedding_pull_eq h a

end abs_value_restriction

theorem abs_value_restriction : arithmetic_height_reduction := by
  intro intermediate_field_matrix_2 h_loc_18551 hPL h_le_2504 h_arg_12056 hUp h_loc_8922 h_ne_zero_828 h_exists_155 h_arg_3723 F _ _ C m hg hm
  obtain ⟨n, z, G, hG⟩ := h_ne_zero_828 F C
  obtain ⟨K, _, _, _, _, j, P, h_arg_12832, -, -, -, log_height_rat_cast_le_1⟩ := h_exists_155 F C n z G hG
  obtain ⟨X, s, N₀, b, hex_100⟩ := h_arg_12056 F K n P
  obtain ⟨B, hB⟩ := hUp F K n P X s N₀ m b hex_100 hm
  have key : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E base_field]
      (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X), (∀ a : F, up (algebraMap F E a) = up a) →
      is_curve_cover p →
      ∃ j' : C'.field →+* K, (∀ y, P.cartier_image_condition E y ↔ y ∈ Set.range j') ∧
        absolute_height_threshold E (Set.range j') X m (finrank ℚ E * B) ∧
        ∀ h, number_field_height_condition_5 C' m h ↔ absolute_height_threshold E (Set.range j') X m h := by
    intro E _ _ _ _ C' p hcomp hp
    obtain ⟨j', hL', hR'⟩ := h_arg_3723 F K C j h_arg_12832 n P log_height_rat_cast_le_1 E C' p hcomp hp
    have hFE : ∀ y, P.cartier_image_condition F y → y ∈ Set.range j' := fun y hy =>
      (hR' y).1 (fun γ _ => hy γ (fun a => γ.commutes a))
    exact ⟨j', hR', hB E C' j' hL' hFE, fun h => h_loc_8922 E K C' j' hL' X m h (hFE _ hex_100.rat) hm⟩
  refine ⟨⟨finrank ℚ F * B, fun E _ _ _ C' p hp => ?_⟩, ?_⟩
  · have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let ι : E →ₐ[F] base_field := IsAlgClosed.lift
    let _ : Algebra E base_field := ι.toRingHom.toAlgebra
    obtain ⟨j', -, hvol, hiff⟩ := key E C' p (fun a => ι.commutes a) hp
    have hd : (finrank F E : ℝ) * (finrank ℚ F * B) = finrank ℚ E * B := by
      rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
    rw [hd]
    exact (hiff _).2 hvol
  · obtain ⟨r, f, h_linIndep_32, h_arg_13366⟩ : ∃ (r : ℕ) (f : Fin r → K), LinearIndependent base_field f ∧
        Submodule.span base_field (Set.range f) = X.R m 0 := by
      have : FiniteDimensional base_field (X.R m 0) := intermediate_field_matrix_2.field_algebra_condition_18 base_field K _
      let bs := Module.finBasis base_field (X.R m 0)
      refine ⟨_, fun i => (bs i : K), bs.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
      have : Set.range (fun i => (bs i : K)) = (X.R m 0).subtype '' Set.range bs := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, bs.span_eq, Submodule.map_top, Submodule.range_subtype]
    obtain ⟨A, hA⟩ := h_le_2504 N₀ (m * N₀ ^ 2 + N₀) m r 1 one_pos le_rfl hm
    obtain ⟨Z, int_109⟩ := hA F K n P X s b f hex_100 h_linIndep_32 h_arg_13366
    obtain ⟨E, _, _, _, hFE, h_loc_11651⟩ := (hPL.plain F).2.1 Z
    obtain ⟨T, -⟩ := hPL.ext E
    obtain ⟨γ, γ', h_arg_9199, -⟩ := int_109 E hFE h_loc_11651 T
    let _ : Algebra F E := (abs_value_restriction.exists_map_of_aeval_eq_zero_iff hFE).toAlgebra
    have : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    obtain ⟨⟨C', p, hp⟩, -⟩ := h_loc_18551 F E C
    obtain ⟨j', hR', -, hiff⟩ := key E C' p (fun a => abs_value_restriction.map_initial_term hFE a) hp
    have h_loc_4613 : {y | P.cartier_image_condition E y} = Set.range j' := Set.ext hR'
    rw [h_loc_4613] at h_arg_9199
    obtain ⟨V, hV⟩ : ∃ V : ℝ, ∀ h ∈ absolute_value_extension_estimate C m, V ≤ (finrank F E : ℝ) * h :=
      ⟨_, fun h hh => (hiff _).1 (hh E C' p hp) r f γ γ' h_arg_9199⟩
    have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
    refine ⟨V / finrank F E, fun h hh => ?_⟩
    rw [div_le_iff₀ hpos, mul_comm]
    exact hV h hh

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
