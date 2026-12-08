import DegreeClassification

namespace ClassificationAudit
open DegreeClassification PowerCliqueWQO PowerCliqueCoverage

theorem official_subsystems_nodup : (subsystems rules).Nodup :=
  enumeration_nodup rules (by decide +kernel)

theorem official_count : (subsystems rules).length=2048 := by decide +kernel

#print axioms upper_quadratic
#print axioms upper_linear
#print axioms lower_quadratic
#print axioms lower_linear
#print axioms empty_trace
#print axioms filter_is_enumerated
#print axioms official_subsystems_nodup
#print axioms official_count
#print axioms degree_counts
#print axioms BoundaryLinear.global_bound
#print axioms LinearMiddle.length_bound
#print axioms MiddleRectangle.balanced_lower
#print axioms MiddleRectangle.literal_return

end ClassificationAudit
