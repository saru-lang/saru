#pragma once

#include <cstdint>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <vector>

#include <nlohmann/json.hpp>

// nlohmann/json 3.12 has no form for these two.
template <typename T>
struct nlohmann::adl_serializer<std::optional<T>> {
    template <typename Json>
    static void to_json(Json& to, const std::optional<T>& value) {
        if (value) to = *value;
        else to = nullptr;
    }
    template <typename Json>
    static void from_json(const Json& from, std::optional<T>& value) {
        if (from.is_null()) value = std::nullopt;
        else value = from.template get<T>();
    }
};

template <typename T>
struct nlohmann::adl_serializer<std::shared_ptr<T>> {
    template <typename Json>
    static void to_json(Json& to, const std::shared_ptr<T>& value) {
        if (value) to = *value;
        else to = nullptr;
    }
    template <typename Json>
    static void from_json(const Json& from, std::shared_ptr<T>& value) {
        if (from.is_null()) value = nullptr;
        else value = std::make_shared<T>(from.template get<T>());
    }
};

struct Geometry {
    std::string type;
    std::vector<std::vector<std::vector<double>>> coordinates;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Geometry, type, coordinates)

struct Feature {
    std::string type;
    std::map<std::string, std::string> properties;
    Geometry geometry;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Feature, type, properties, geometry)

struct Place {
    std::string type;
    std::vector<Feature> features;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Place, type, features)

struct Event {
    std::optional<std::string> description;
    int64_t id;
    std::optional<std::string> logo;
    std::string name;
    std::vector<int64_t> subTopicIds;
    std::optional<std::string> subjectCode;
    std::optional<std::string> subtitle;
    std::vector<int64_t> topicIds;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Event, description, id, logo, name, subTopicIds, subjectCode, subtitle, topicIds)

struct Price {
    int64_t amount;
    int64_t audienceSubCategoryId;
    int64_t seatCategoryId;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Price, amount, audienceSubCategoryId, seatCategoryId)

struct Area {
    int64_t areaId;
    std::vector<int64_t> blockIds;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Area, areaId, blockIds)

struct SeatCategory {
    std::vector<Area> areas;
    int64_t seatCategoryId;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(SeatCategory, areas, seatCategoryId)

struct Performance {
    int64_t eventId;
    int64_t id;
    std::optional<std::string> logo;
    std::optional<std::string> name;
    std::vector<Price> prices;
    std::vector<SeatCategory> seatCategories;
    std::optional<std::string> seatMapImage;
    int64_t start;
    std::string venueCode;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Performance, eventId, id, logo, name, prices, seatCategories, seatMapImage, start, venueCode)

struct Catalog {
    std::map<std::string, std::string> areaNames;
    std::map<std::string, std::string> audienceSubCategoryNames;
    std::map<std::string, std::string> blockNames;
    std::map<std::string, Event> events;
    std::vector<Performance> performances;
    std::map<std::string, std::string> seatCategoryNames;
    std::map<std::string, std::string> subTopicNames;
    std::map<std::string, std::string> subjectNames;
    std::map<std::string, std::string> topicNames;
    std::map<std::string, std::vector<int64_t>> topicSubTopics;
    std::map<std::string, std::string> venueNames;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Catalog, areaNames, audienceSubCategoryNames, blockNames, events, performances, seatCategoryNames, subTopicNames, subjectNames, topicNames, topicSubTopics, venueNames)

struct Metadata {
    std::string result_type;
    std::string iso_language_code;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Metadata, result_type, iso_language_code)

struct Link {
    std::string url;
    std::string expanded_url;
    std::string display_url;
    std::vector<int64_t> indices;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Link, url, expanded_url, display_url, indices)

struct Links {
    std::vector<Link> urls;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Links, urls)

struct UserEntities {
    std::optional<Links> url;
    Links description;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(UserEntities, url, description)

struct User {
    int64_t id;
    std::string id_str;
    std::string name;
    std::string screen_name;
    std::string location;
    std::string description;
    std::optional<std::string> url;
    UserEntities entities;
    int64_t followers_count;
    int64_t friends_count;
    int64_t listed_count;
    std::string created_at;
    int64_t favourites_count;
    std::optional<int64_t> utc_offset;
    std::optional<std::string> time_zone;
    bool geo_enabled;
    bool verified;
    int64_t statuses_count;
    std::string lang;
    bool contributors_enabled;
    bool is_translator;
    bool is_translation_enabled;
    std::string profile_background_color;
    std::string profile_background_image_url;
    std::string profile_background_image_url_https;
    bool profile_background_tile;
    std::string profile_image_url;
    std::string profile_image_url_https;
    std::optional<std::string> profile_banner_url;
    bool following;
    bool follow_request_sent;
    bool notifications;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(User, id, id_str, name, screen_name, location, description, url, entities, followers_count, friends_count, listed_count, created_at, favourites_count, utc_offset, time_zone, geo_enabled, verified, statuses_count, lang, contributors_enabled, is_translator, is_translation_enabled, profile_background_color, profile_background_image_url, profile_background_image_url_https, profile_background_tile, profile_image_url, profile_image_url_https, profile_banner_url, following, follow_request_sent, notifications)

struct Hashtag {
    std::string text;
    std::vector<int64_t> indices;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Hashtag, text, indices)

struct Mention {
    std::string screen_name;
    std::string name;
    int64_t id;
    std::string id_str;
    std::vector<int64_t> indices;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Mention, screen_name, name, id, id_str, indices)

struct Size {
    int64_t w;
    int64_t h;
    std::string resize;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Size, w, h, resize)

struct Sizes {
    Size medium;
    Size small;
    Size thumb;
    Size large;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Sizes, medium, small, thumb, large)

struct Media {
    int64_t id;
    std::string id_str;
    std::vector<int64_t> indices;
    std::string media_url;
    std::string media_url_https;
    std::string url;
    std::string display_url;
    std::string expanded_url;
    std::string type;
    Sizes sizes;
    std::optional<int64_t> source_status_id;
    std::optional<std::string> source_status_id_str;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Media, id, id_str, indices, media_url, media_url_https, url, display_url, expanded_url, type, sizes, source_status_id, source_status_id_str)

struct Entities {
    std::vector<Hashtag> hashtags;
    std::vector<Link> urls;
    std::vector<Mention> user_mentions;
    std::optional<std::vector<Media>> media;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Entities, hashtags, urls, user_mentions, media)

struct Status {
    Metadata metadata;
    std::string created_at;
    int64_t id;
    std::string id_str;
    std::string text;
    std::string source;
    bool truncated;
    std::optional<int64_t> in_reply_to_status_id;
    std::optional<std::string> in_reply_to_status_id_str;
    std::optional<int64_t> in_reply_to_user_id;
    std::optional<std::string> in_reply_to_user_id_str;
    std::optional<std::string> in_reply_to_screen_name;
    User user;
    std::optional<std::string> geo;
    std::optional<std::string> coordinates;
    std::optional<std::string> place;
    std::optional<std::string> contributors;
    std::shared_ptr<Status> retweeted_status;
    int64_t retweet_count;
    int64_t favorite_count;
    Entities entities;
    bool favorited;
    bool retweeted;
    std::optional<bool> possibly_sensitive;
    std::string lang;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Status, metadata, created_at, id, id_str, text, source, truncated, in_reply_to_status_id, in_reply_to_status_id_str, in_reply_to_user_id, in_reply_to_user_id_str, in_reply_to_screen_name, user, geo, coordinates, place, contributors, retweeted_status, retweet_count, favorite_count, entities, favorited, retweeted, possibly_sensitive, lang)

struct SearchMetadata {
    double completed_in;
    int64_t max_id;
    std::string max_id_str;
    std::string next_results;
    std::string query;
    std::string refresh_url;
    int64_t count;
    int64_t since_id;
    std::string since_id_str;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(SearchMetadata, completed_in, max_id, max_id_str, next_results, query, refresh_url, count, since_id, since_id_str)

struct Search {
    std::vector<Status> statuses;
    SearchMetadata search_metadata;
};
NLOHMANN_DEFINE_TYPE_NON_INTRUSIVE_WITH_DEFAULT(Search, statuses, search_metadata)
