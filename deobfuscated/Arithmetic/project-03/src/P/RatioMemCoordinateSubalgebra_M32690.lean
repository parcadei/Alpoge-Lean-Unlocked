module
public import P.PolynomialDegreeCondition_M13695

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

variable {B S R K C : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]

private theorem ratio_mem_coordinate_subalgebra [Algebra R K] (x : C → Kˣ) (a c : C) :
    ((x a * (x c)⁻¹ : Kˣ) : K) ∈ coordinate_subalgebra R x c :=
  Algebra.subset_adjoin ⟨a, rfl⟩

private theorem map_unit_ratio [Algebra S K] {x : C → Sˣ} {y : C → Kˣ}
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (a c : C) :
    algebraMap S K ((x a * (x c)⁻¹ : Sˣ) : S) = ((y a * (y c)⁻¹ : Kˣ) : K) := by
  obtain rfl : y = fun a => Units.map (algebraMap S K : S →* K) (x a) :=
    funext fun a => Units.ext (hy a)
  rw [← map_inv, ← map_mul]
  rfl

private theorem ratio_algebra_eq_adjoin [Algebra R K] [Algebra S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) :
    coordinate_subalgebra R y c =
      Algebra.adjoin R (algebraMap S K '' Set.range fun a => ((x a * (x c)⁻¹ : Sˣ) : S)) := by
  rw [coordinate_subalgebra, ← Set.range_comp]
  simp only [Function.comp_def, map_unit_ratio hy]

private theorem coordinate_subalgebra_map_mem [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K] {x : C → Sˣ}
    {y : C → Kˣ} (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c : C) {v : S}
    (wed_100 : v ∈ coordinate_subalgebra B x c) : algebraMap S K v ∈ coordinate_subalgebra R y c := by
  rw [ratio_algebra_eq_adjoin hy]
  unfold coordinate_subalgebra at wed_100
  induction wed_100 using Algebra.adjoin_induction with
  | mem v wed_100 => exact Algebra.subset_adjoin (Set.mem_image_of_mem _ wed_100)
  | algebraMap b =>
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply B R K]
    exact Subalgebra.algebraMap_mem _ _
  | add v w _ _ wed_100 hw => rw [map_add]; exact add_mem wed_100 hw
  | mul v w _ _ wed_100 hw => rw [map_mul]; exact mul_mem wed_100 hw

private theorem adjoin_range_eq_top_of_pushout [Algebra B S] [Algebra B R] [Algebra B K]
    [Algebra R K] [Algebra S K] [IsScalarTower B R K] [IsScalarTower B S K]
    [Algebra.IsPushout B R S K] : Algebra.adjoin R (Set.range (algebraMap S K)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  refine (Algebra.IsPushout.out (R := B) (S := R) (R' := S) (S' := K)).inductionOn z
    (fun v => Algebra.subset_adjoin ⟨v, rfl⟩) (fun r _ hz => Subalgebra.smul_mem _ hz r)
    fun _ _ hz hw => add_mem hz hw

private theorem exists_coordinate_subalgebra_lift [Algebra B S] [Algebra R K] [Algebra S K]
    (h_loc_12721 : coordinate_subalgebra_denominator_clearing) {x : C → Sˣ} {y : C → Kˣ} {o : C} (hxo : x o = 1)
    (hy : ∀ a, (y a : K) = algebraMap S K (x a)) (c c' : C) (v : S)
    (wed_100 : v ∈ coordinate_subalgebra B x c) :
    ∃ τ ∈ coordinate_subalgebra B x c', τ * v ∈ coordinate_subalgebra B x c' ∧
      ∃ θ ∈ coordinate_subalgebra R y c ⊔ coordinate_subalgebra R y c', θ * algebraMap S K τ = 1 := by
  obtain ⟨N, hN⟩ := (h_loc_12721 B S C x o hxo).2 c c' v wed_100
  refine ⟨_, pow_mem (ratio_mem_coordinate_subalgebra x c c') N, hN, ((y c' * (y c)⁻¹ : Kˣ) : K) ^ N,
    Algebra.mem_sup_left (pow_mem (ratio_mem_coordinate_subalgebra y c' c) N), ?_⟩
  rw [map_pow, map_unit_ratio hy, ← mul_pow, ← Units.val_mul,
    show y c' * (y c)⁻¹ * (y c * (y c')⁻¹) = 1 by group, Units.val_one, one_pow]

theorem polynomial_algebra_property : polynomial_specialization_hypothesis := by
  intro hsplit h_loc_12721 has_deriv_at_radial_eval hframe B S R K C _ _ _ _ _ _ _ _ _ _ _ _ _ _ g n n' 𝔞 x y o e hn hxo
    hy hadj hsmooth h_loc_10914 h_loc_16134 hinj h_loc_18213 h_mem_816
  have hyo : y o = 1 := Units.ext (by rw [hy, hxo, Units.val_one, map_one, Units.val_one])
  obtain ⟨D, h_loc_19942, h_arg_3868, h_le_267⟩ := hframe B S g e
  choose F hF h_arg_11343 using fun a => has_deriv_at_radial_eval B S R K (D a)
  refine ⟨{
    base := algebraMap B R
    red := algebraMap S K
    residue_expansion_of_constant := fun b =>
      (IsScalarTower.algebraMap_apply B S K b).symm.trans (IsScalarTower.algebraMap_apply B R K b)
    injective := hinj
    adjoin_range_red_eq_top := adjoin_range_eq_top_of_pushout (B := B)
    lt := hn
    local_ideal_lift := coordinate_subalgebra B x
    exists_chart_for_parameter_fiber := coordinate_subalgebra R y
    overlap := fun c c' => coordinate_subalgebra R y c ⊔ coordinate_subalgebra R y c'
    pole := fun c => ((y c)⁻¹ : Kˣ)
    origin := o
    homogeneous_coordinate_mem := fun c => by
      simpa [hyo] using ratio_mem_coordinate_subalgebra (R := R) y o c
    pole_origin := by simp [hyo]
    reduction_mem_chart := fun c _ wed_100 => coordinate_subalgebra_map_mem hy c wed_100
    chart_le_overlap := fun _ _ => le_sup_left
    chart_le_overlap_1 := fun _ _ => le_sup_right
    exists_unit := (h_loc_12721 B S C x o hxo).1 hadj
    exists_mul_mem := exists_coordinate_subalgebra_lift h_loc_12721 hxo hy
    smooth := hsmooth
    coordinate_derivations_1 := D
    field := F
    action_red := hF
    field_mem_fiber := fun a c z hz => by
      have hs : ∀ v ∈ Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S),
          D a v ∈ Algebra.adjoin B (Set.range fun b => ((x b * (x c)⁻¹ : Sˣ) : S)) :=
        fun v wed_100 => h_le_267 _ (by rintro _ ⟨b, rfl⟩ a'; exact h_loc_10914 c b a') a v
          (Algebra.subset_adjoin wed_100)
      rw [ratio_algebra_eq_adjoin hy] at hz ⊢
      exact h_arg_11343 a _ hs z hz
    coframe := e
    expand := h_loc_19942
    dual := fun c a => by
      obtain ⟨m, u, v, huv, he⟩ := h_loc_16134 c a
      exact ⟨m, u, v, huv, h_arg_3868 a m u v he⟩
    cech := hsplit R K C 𝔞 y o n h_loc_18213 hyo h_mem_816 },
    rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, fun a v => ?_⟩
  rw [h_loc_19942 v, e.repr_sum_self]

end w_arith.AbelianHeights_1.valuation_level_condition
