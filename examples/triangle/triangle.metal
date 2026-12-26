#include <metal_stdlib>
using namespace metal;

struct Corner { packed_float2 at; packed_float3 color; };
struct Now { float turn; float wide; };
struct Point { float4 place [[position]]; float3 color; };

vertex Point place(uint i [[vertex_id]], const device Corner *corners [[buffer(0)]], constant Now &now [[buffer(1)]]) {
    float2 at = corners[i].at;
    float c = cos(now.turn), s = sin(now.turn);
    at = float2(at.x * c - at.y * s, at.x * s + at.y * c);
    return { float4(at.x / now.wide, at.y, 0, 1), float3(corners[i].color) };
}

fragment float4 paint(Point p [[stage_in]]) { return float4(p.color, 1); }
