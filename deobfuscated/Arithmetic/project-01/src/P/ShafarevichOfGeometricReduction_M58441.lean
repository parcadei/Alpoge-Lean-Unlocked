import P.PolynomialSizeBounds_M82975
import P.ExistsSpanningFieldGenerators_M10104

theorem SmoothHypersurfaces_1.shafarevich_of_geometric_reduction : SmoothHypersurfaces_1.Szpiro_1 → SmoothHypersurfaces_1.shafarevich_finiteness_3 := by
  intro h n d d3 K _ _ S
  obtain ⟨c, h⟩ := h n d (Module.finrank ℚ K) d3
  exact ⟨(SmoothHypersurfaces_1.PolynomialSpan_4.fin (SmoothHypersurfaces_1.PolynomialSpan_4.exists_spanning_field_generators _)).toFinset, fun F f r => (h K rfl S F f r).imp fun a => .imp fun g u => (Set.Finite.mem_toFinset _).2 ⟨SmoothHypersurfaces_1.PolynomialSpan_4.hom f a g.val, u⟩⟩
